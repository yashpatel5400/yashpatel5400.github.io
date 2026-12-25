#!/bin/bash
# Double-click to see the site at http://localhost:4000. Close the window to stop.
cd "$(dirname "$0")" || exit 1
URL="http://localhost:4000/"

if curl -s -o /dev/null --max-time 2 "$URL"; then
  echo "Something is already running at $URL. Opening it."
  open "$URL"
  exit 0
fi

echo "Building the site. The first build can take a minute."
( for _ in $(seq 1 180); do
    sleep 1
    if curl -s -o /dev/null --max-time 2 "$URL"; then open "$URL"; exit; fi
  done ) &
OPENER=$!

bundle exec jekyll serve --port 4000
STATUS=$?
kill "$OPENER" 2>/dev/null
if [ $STATUS -ne 0 ] && [ $STATUS -ne 130 ]; then
  echo
  echo "The preview didn't start. Copy the message above to Claude."
  read -r -p "Press Return to close."
fi
