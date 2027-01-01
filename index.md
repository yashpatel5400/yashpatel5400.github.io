---
layout: home
title: Yash Patel
---

<div class="home-columns">
<aside class="home-side" aria-label="Contact and profiles">
<img src="{{ '/headshot.jpg' | relative_url }}" alt="Yash Patel" width="200" height="200">
{% include links.html class="side-links" %}
{% include side-contents.html %}
</aside>

<div class="home-main">
<div class="intro">
<p class="intro-lead">I'm most excited about using ML to accelerate scientific and mathematical discovery.</p>
<p>Hi! I'm a research engineer at <a href="https://harmonic.fun/">Harmonic</a> working primarily on post-training and search algorithms. I have previously worked as a research fellow at <a href="#anthropic">Anthropic</a> on robotics red-teaming, a senior software engineer at <a href="#meta">Meta</a> on computer vision/graphics (including <a href="#patents">patented</a> work on holographic calling), and a PhD software engineering intern at <a href="#waymo">Waymo</a> on importance sampling. I studied uncertainty quantification, robust decision-making, and AI for Science (PDE surrogate models) at the <a href="#university-of-michigan">University of Michigan (PhD)</a> and math &amp; CS at <a href="#princeton">Princeton University (BA)</a>.</p>
<p>I have significant coding experience in C++, Python/PyTorch, OpenGL/GLSL, OpenCL, and Unity and research experience in <a href="#ai_for_science">PDE surrogate modeling</a>, <a href="#uq_methods">uncertainty quantification</a>, <a href="#robust_decision_making">robust/convex optimization</a>, <a href="#waymo">rare-event detection</a>, and <a href="https://proceedings.mlr.press/v300/patel26b.html" target="_blank" rel="noopener">control theory</a>.</p>
</div>

{% include home-contents.html %}


<section class="part" id="experience">
<h2 class="part-title">Experience <span class="num" aria-hidden="true">I</span></h2>

<div class="timeline">
<div class="timeline-item" id="harmonic">
  <div class="timeline-logo">
    <a href="https://harmonic.fun/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/harmonic.png' | relative_url }}" alt="Harmonic logo" loading="lazy">
    </a>
  </div>
<div class="timeline-content">
<div class="timeline-heading">
<span class="timeline-organization"><a href="https://harmonic.fun/">Harmonic</a></span>
<span class="timeline-duration"><strong>Jan 2026 – Present</strong></span>
</div>
<p class="timeline-role">Research Engineer</p>
<ul class="timeline-description-list">
<li>Built RL environments and evals for formally verifying C, Verilog, and Rust programs in Lean.</li>
<li>Ran large-scale (1000+ GPU) agentic post-training on these environments with <a href="https://github.com/radixark/miles" target="_blank" rel="noopener">miles</a> (Megatron-LM training, SGLang rollouts).</li>
<li>Ran and improved the stability of the expert-iteration training pipeline for the 100B+ parameter policy/value Monte Carlo graph search model in <a href="https://auth.aristotle.harmonic.fun/" target="_blank" rel="noopener">Aristotle</a>.</li>
</ul>
</div>
</div>
<div class="timeline-item" id="anthropic">
  <div class="timeline-logo">
    <a href="https://www.anthropic.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/anthropic.png' | relative_url }}" alt="Anthropic logo" loading="lazy">
    </a>
  </div>
<div class="timeline-content">
<div class="timeline-heading">
<span class="timeline-organization"><a href="https://www.anthropic.com/">Anthropic</a></span>
<span class="timeline-duration"><strong>Nov 2025 – Jan 2026</strong></span>
</div>
<p class="timeline-role">Research Engineer, AI Safety Fellowship</p>
<p class="timeline-description">
          Worked on the safety of frontier models on the <a href="https://red.anthropic.com/" target="_blank" rel="noopener">Frontier Red Team</a> by creating an embodied robotics eval harness in MuJoCo. Selected as one of 32 researchers out of 2,000+ applicants.
        </p>
</div>
</div>
<div class="timeline-item" id="university-of-michigan">
  <div class="timeline-logo">
    <a href="https://umich.edu/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/university-of-michigan.png' | relative_url }}" alt="University of Michigan logo" loading="lazy">
    </a>
  </div>
<div class="timeline-content">
<div class="timeline-heading">
<span class="timeline-organization"><a href="https://umich.edu/">University of Michigan</a></span>
<span class="timeline-duration"><strong>Sep 2021 – Dec 2025</strong></span>
</div>
<p class="timeline-role">PhD in Statistics · <a class="timeline-mentor" href="https://ambujtewari.github.io/" rel="noopener" target="_blank">Ambuj Tewari</a></p>
<div class="timeline-description">
          My research focuses during my PhD were on <a href="#uq_methods">principled uncertainty quantification</a>, <a href="#robust_decision_making">robust decision-making</a>, and <a href="#ai_for_science">AI for Science</a>. Given the importance of uncertainty in evaluating scientific hypotheses, my work primarily centered around one core question:
          <br/>
          <i class="timeline-question">
          How can we design principled uncertainty estimates for black-box models and use such uncertainty optimally for decision-making?
          </i>
          Some highlights:
          <ul class="timeline-description-list">
          <li>Conformally Robust Decision Making [<a href="http://yashpatel5400.github.io/static/files/thesis_phd.pdf">PhD Thesis</a>] </li>
          <li>Outstanding First-Year Ph.D. Student Award (2022) </li>
          <li>Outstanding GSI Team Award (2022): Helped create the introductory <a href="https://www.ambujtewari.com/stats315-winter2022/">deep learning statistics course</a> </li>
          <li>NSF GRFP Honorable Mention (2020, 2022)</li>
          </ul>
</div>
<div class="timeline-subitems">
<div class="timeline-subitem" id="waymo">
  <div class="timeline-subitem-logo">
    <a href="https://waymo.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/waymo.png' | relative_url }}" alt="Waymo logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://waymo.com/">Waymo</a></span>
<span class="timeline-subitem-duration">Jun 2025 – Sep 2025</span>
</div>
<p class="timeline-subitem-role">Software Engineering PhD Intern, Simulations · <a class="timeline-mentor" href="https://amansinha.com/" rel="noopener" target="_blank">Aman Sinha</a></p>
<p class="timeline-subitem-note">
                Implemented an ADMM-based distributed convex optimization algorithm in C++ for importance sampling of rare events, achieving a 20x speedup in the eval pipeline.
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.bose.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/bose.png' | relative_url }}" alt="Bose logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.bose.com/">Bose</a></span>
<span class="timeline-subitem-duration">Jan 2025 – Jun 2025</span>
</div>
<p class="timeline-subitem-role">Machine Learning Research Co-op · <a class="timeline-mentor" href="https://scholar.google.com/citations?user=wkPH71QAAAAJ&amp;hl=en" rel="noopener" target="_blank">Russell Izadi</a>, <a class="timeline-mentor" href="https://zangsir.github.io/" rel="noopener" target="_blank">Shuo Zhang</a></p>
<p class="timeline-subitem-note">
                Implemented SAC and PPO for adaptive-FIR noise cancellation (PyTorch). Developed a novel transformer-based Wiener filter adaptation that outperforms FxLMS by 10% in noise reduction (dB). Performed linear system identification and analyzed transfer functions to assess ML filtering.
              </p>
</div>
</div>
</div>
</div>
</div>
<div class="timeline-item" id="meta">
  <div class="timeline-logo">
    <a href="https://www.meta.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/meta.png' | relative_url }}" alt="Meta logo" loading="lazy">
    </a>
  </div>
<div class="timeline-content">
<div class="timeline-heading">
<span class="timeline-organization"><a href="https://www.meta.com/">Meta</a></span>
<span class="timeline-duration"><strong>Jul 2018 – Sep 2021</strong></span>
</div>
<p class="timeline-role">Senior Software Engineer (IC5) · <a class="timeline-mentor" href="https://scholar.google.com/citations?user=hGJS1NkAAAAJ&amp;hl=en" rel="noopener" target="_blank">Albert Parra Pozo</a></p>
<div class="timeline-description">
          At Facebook, I worked on a number of projects, generally in 3D rendering and reconstruction. Some highlights:
          <ul class="timeline-description-list">
<li>Designed and implemented a novel real-time (72 FPS) dynamic object reconstruction algorithm for 300k+ vertex meshes in Unity HLSL/C# based on linear-blend skinning (LBS).</li>
<li>Implemented real-time (72 FPS) point cloud, dense mesh, and TSDF (KinectFusion) scene reconstruction &amp; rendering on HMDs and lenticular displays with C++/OpenGL/GLES/OpenCL.</li>
<li>Implemented a gaze-correction model in PyTorch and optimized it via Qualcomm SNPE and QAT to run at 30 FPS on a Qualcomm SoC for Portal. Added PyTorch-JIT-to-Caffe2 translation for quantized nodes.</li>
<li>Added distributed rendering with Docker, RabbitMQ, and Kubernetes to <a href="https://bkcabralwebsite.appspot.com/An-Integrated-6DoF-Video-Camera-and-System-Design.pdf">Manifold</a> camera (<a href="https://github.com/facebook/facebook360_dep/tree/main" rel="noopener" target="_blank">code</a>). Reduced depth estimation time by 30%.</li>
</ul>
</div>
</div>
</div>
<div class="timeline-item" id="princeton">
  <div class="timeline-logo">
    <a href="https://www.princeton.edu/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/princeton.png' | relative_url }}" alt="Princeton University / Hyperloop logo" loading="lazy">
    </a>
  </div>
<div class="timeline-content">
<div class="timeline-heading">
<span class="timeline-organization"><a href="https://www.princeton.edu/">Princeton University</a></span>
<span class="timeline-duration"><strong>Sep 2014 – May 2018</strong></span>
</div>
<p class="timeline-role">A.B. in Mathematics · <a class="timeline-mentor" href="https://www.cs.princeton.edu/~smattw/" rel="noopener" target="_blank">Matt Weinberg</a><br/>
        Certificates in Applications of Computing, Statistics &amp; ML</p>
<div class="timeline-description">
          My interests over undergrad meandered through many areas. Some highlights:
          <ul class="timeline-description-list">
<li>HyperLoop Pod Design [<a href="http://yashpatel5400.github.io/files/hyperloop.pdf">Project Report</a>]</li>
<i>Princeton University Project Founder &amp; Lead, 2015-2017</i><br/>
<i>2x Top 30 Team, International SpaceX HyperLoop Pod Design Competition</i><br/>
<li>Deanonymizing Bitcoin Transactions: An Investigative Study On Large-scale Graph Clustering [<a href="http://yashpatel5400.github.io/files/deanonymization.pdf">Senior Thesis</a>]</li>
<li>Tesla Autopilot Analysis [<a href="http://yashpatel5400.github.io/files/tesla.pdf">Project Report</a>] </li>
<li>Neural Branch Predictor [<a href="https://yashpatel5400.github.io/neuropath/">Website</a>] [<a href="https://github.com/yashpatel5400/neuropath/">Code</a>] </li>
</ul>
</div>
<div class="timeline-subitems">
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://polymarket.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/polymarket.png' | relative_url }}" alt="Polymarket logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://polymarket.com/">Polymarket</a></span>
<span class="timeline-subitem-duration">Jan 2018 – Jun 2018</span>
</div>
<p class="timeline-subitem-role">Early-Stage Developer · <a class="timeline-mentor" href="https://en.wikipedia.org/wiki/Shayne_Coplan" rel="noopener" target="_blank">Shayne Coplan</a></p>
<p class="timeline-subitem-note">
                Worked on core pre-ICO development, integrating Bancor protocol liquidity and exchanges with the primary TokenDAO in Solidity (Truffle.js, testrpc, geth).
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.amazon.com/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/amazon.png' | relative_url }}" alt="Amazon logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.amazon.com/">Amazon</a></span>
<span class="timeline-subitem-duration">Jun 2017 – Aug 2017</span>
</div>
<p class="timeline-subitem-role">Software Engineering Intern</p>
<p class="timeline-subitem-note">
                Built a Java Spring MVC debugging service for Kiva Picking Optimization team. Deployed globally via AWS (EC2, S3, SNS).
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.linkedin.com/company/openloop/about/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/openloop.png' | relative_url }}" alt="OpenLoop coalition logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.linkedin.com/company/openloop/about/">OpenLoop</a></span>
<span class="timeline-subitem-duration">Jan 2015 – May 2016</span>
</div>
<p class="timeline-subitem-role">Co-founder &amp; Princeton University Lead</p>
<p class="timeline-subitem-note">
                Co-founded a coalition of six top universities (<a href="https://www.linkedin.com/company/openloop/about/" rel="noopener" target="_blank">OpenLoop</a>), raised &gt;$150,000, and built an 18 ft functional pod selected as one of 30 teams in the International SpaceX HyperLoop Pod Design Competition (<a href="{{ '/static/images/openloop.png' | relative_url }}" rel="noopener" target="_blank">Pod</a>).
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.columbia.edu/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/columbia.png' | relative_url }}" alt="Columbia University logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.columbia.edu/">Columbia University</a></span>
<span class="timeline-subitem-duration">May 2015 – Aug 2015</span>
</div>
<p class="timeline-subitem-role">Research Intern · <a class="timeline-mentor" href="https://abdulforsenate.com/" rel="noopener" target="_blank">Abdulrahman El-Sayed</a></p>
<p class="timeline-subitem-note">
                Developed and simulated agent-based models of self-efficacy dynamics for sexual minority populations enrolled in exercise coach programs (<a href="https://github.com/yashpatel5400/SexualEqualityABM" rel="noopener" target="_blank">code</a>).
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.pppl.gov/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/pppl.png' | relative_url }}" alt="Princeton Plasma Physics Lab logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.pppl.gov/">Princeton Plasma Physics Lab</a></span>
<span class="timeline-subitem-duration">Jun 2013 – Mar 2014</span>
</div>
<p class="timeline-subitem-role">Research Intern · <a class="timeline-mentor" href="https://www.princeton.edu/~idodin/" rel="noopener" target="_blank">Ilya Dodin</a></p>
<p class="timeline-subitem-note">
                Developed FDTD numerical simulations in C++/Python of the Vlasov equation (<a href="https://arxiv.org/abs/1006.3717" rel="noopener" target="_blank">reference</a>) to study plasma evolution (<a href="https://yashpatel5400.github.io/files/cos.mp4" rel="noopener" target="_blank">video</a>).
              </p>
</div>
</div>
<div class="timeline-subitem">
  <div class="timeline-subitem-logo">
    <a href="https://www.rutgers.edu/" target="_blank" rel="noopener">
      <img src="{{ '/static/images/timeline/rutgers.png' | relative_url }}" alt="Rutgers University logo" loading="lazy">
    </a>
  </div>
<div class="timeline-subitem-content">
<div class="timeline-subitem-heading">
<span class="timeline-subitem-organization"><a href="https://www.rutgers.edu/">Rutgers University</a></span>
<span class="timeline-subitem-duration">Jun 2012 – Aug 2012</span>
</div>
<p class="timeline-subitem-role">Research Intern · <a class="timeline-mentor" href="https://sasn.rutgers.edu/michael-shiflett" target="_blank" rel="noopener">Michael Shiflett</a></p>
<p class="timeline-subitem-note">
                Prepared brain slices and performed data analysis to investigate the role of axonal guidance in the social withdrawal of mice with NRP2 gene mutations.
              </p>
</div>
</div>
</div>
</div>
</div>
</div>
</section>

<section class="part" id="papers">
<h2 class="part-title">Selected Papers <span class="num" aria-hidden="true">II</span></h2>

<p class="part-intro">My work has largely focused on developing methods with end-to-end statistical guarantees to create reliable machine learning systems and layering robust decision-making on top of such uncertainty estimates, especially for scientific applications. My projects largely split into three headings: <a href="#ai_for_science">AI for Science</a>, <a href="#uq_methods">uncertainty quantification methodology</a>, and <a href="#robust_decision_making">robust decision-making</a>.</p>

<h3 id="ai_for_science">AI for Science</h3>

<h4>Operator learning and PDE surrogates</h4>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/siam.png' | relative_url }}" alt="SIAM logo">
  <p class="entry-title"><a href="https://arxiv.org/abs/2602.08215" target="_blank" rel="noopener">Distribution-Free Robust Predict-Then-Optimize in Function Spaces</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/fpo" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">SIAM/ASA Journal on Uncertainty Quantification (JUQ), 2026 (to appear)</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/iclr.png' | relative_url }}" alt="ICLR logo">
  <p class="entry-title"><a href="https://openreview.net/forum?id=X63V2CWjj3" target="_blank" rel="noopener">Continuum Transformers Perform In-Context Learning by Operator Gradient Descent</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/opicl" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">International Conference on Learning Representations (ICLR), 2026</p>
  <p class="entry-authors"><b>Patel, Y.*</b>, Mishra, A.* (* equal contribution), Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/iclr.png' | relative_url }}" alt="ICLR logo">
  <p class="entry-title"><a href="https://arxiv.org/abs/2509.24814" target="_blank" rel="noopener">A Greedy PDE Router for Blending Neural Operators and Classical Methods</a> <span class="entry-link">(<a href="https://github.com/srayan00/greedy-hybrid-pde" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">International Conference on Learning Representations (ICLR), 2027</p>
  <p class="entry-authors">Rayan, S., <b>Patel, Y.</b>, Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/arxiv.png' | relative_url }}" alt="arXiv logo">
  <p class="entry-title"><a href="https://arxiv.org/abs/2505.18288" target="_blank" rel="noopener">Operator Learning for Schrödinger Equation: Unitarity, Error Bounds, and Time Generalization</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/schrodinger_op" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">In Submission</p>
  <p class="entry-authors"><b>Patel, Y.*</b>, Subedi, U.* (* equal contribution), Tewari, A.</p>
</div>

<h3 id="uq_methods">Uncertainty Quantification Methodology</h3>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/neurips.png' | relative_url }}" alt="NeurIPS logo">
  <p class="entry-title"><a href="https://proceedings.neurips.cc/paper_files/paper/2025/hash/fc1dce23e0ba01d3b691789cfd4f65c3-Abstract-Conference.html" target="_blank" rel="noopener">Conformal Prediction for Ensembles: Improving Efficiency via Score-Based Aggregation</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/fusioncp" target="_blank" rel="noopener">code</a>)</span> <span class="entry-link">(<a href="{{ '/static/files/posters/Conformal_Prediction_for_Ensembles_Poster.pdf' | relative_url }}" target="_blank" rel="noopener">poster</a>)</span></p>
  <p class="entry-venue">Neural Information Processing Systems (NeurIPS), 2025</p>
  <p class="entry-authors">Rivera, E.O.* , <b>Patel, Y.*</b> (* equal contribution), Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/icml.png' | relative_url }}" alt="ICML logo">
  <p class="entry-title"><a href="https://proceedings.mlr.press/v235/patel24a.html" target="_blank" rel="noopener">Variational Inference with Coverage Guarantees in Simulation-Based Inference</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/canvi" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">International Conference on Machine Learning (ICML), 2024</p>
  <p class="entry-authors"><b>Patel, Y.</b>, McNamara, D., Loper, J., Regier, J., Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/arxiv.png' | relative_url }}" alt="arXiv logo">
  <p class="entry-title">Goldilocks: Optimal Importance Sampling with Constraints for Rate Estimation</p>
  <p class="entry-venue">In Submission</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Sinha, A.</p>
</div>

<h3 id="robust_decision_making">Robust Decision-Making</h3>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/aistats.png' | relative_url }}" alt="AISTATS logo">
  <p class="entry-title"><a href="https://proceedings.mlr.press/v238/patel24a.html" target="_blank" rel="noopener">Conformal Contextual Robust Optimization</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/csi" target="_blank" rel="noopener">code</a>)</span> <span class="entry-link">(<a href="{{ '/static/files/posters/Conformal_Contextual_Robust_Optimization_Poster.pdf' | relative_url }}" target="_blank" rel="noopener">poster</a>)</span></p>
  <p class="entry-venue">International Conference on Artificial Intelligence and Statistics (AISTATS), 2024 (<b>Oral</b>)</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Rayan, S., Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/aistats.png' | relative_url }}" alt="AISTATS logo">
  <p class="entry-title"><a href="https://proceedings.mlr.press/v300/patel26b.html" target="_blank" rel="noopener">Conformal Robust Control of Linear Systems</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/crc" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">International Conference on Artificial Intelligence and Statistics (AISTATS), 2026</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Rayan, S., Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/icml.png' | relative_url }}" alt="ICML logo">
  <p class="entry-title"><a href="https://openreview.net/pdf?id=WavglEUVTR" target="_blank" rel="noopener">Non-Parametric Conformal Distributionally Robust Optimization</a></p>
  <p class="entry-venue">ICML Workshop on Structured Probabilistic Inference &amp; Generative Modeling, 2024</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Cao, G., Tewari, A.</p>
</div>

<h3 id="scientific_inference">Inference from Scientific Measurements</h3>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/acs.png' | relative_url }}" alt="ACS logo">
  <p class="entry-title"><a href="https://doi.org/10.1021/acsmeasuresciau.6c00002" target="_blank" rel="noopener">Improved Microplastic Identification from Simultaneously Collected Photothermal Infrared and Raman Spectra Using Multiview Conformal Prediction</a></p>
  <p class="entry-venue">ACS Measurement Science Au, 2026</p>
  <p class="entry-authors">Parham, R.L., Ochoa Rivera, E., Ayala, A.M., Clough, M.E., <b>Patel, Y.</b>, McNeil, A.J., Tewari, A., Ault, A.P.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/icml.png' | relative_url }}" alt="ICML logo">
  <p class="entry-title"><a href="https://ml4astro.github.io/icml2023/assets/37.pdf" target="_blank" rel="noopener">Diffusion Models for Probabilistic Deconvolution of Galaxy Images</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/galgen" target="_blank" rel="noopener">code</a>)</span></p>
  <p class="entry-venue">ICML Machine Learning for Astrophysics Workshop, 2023</p>
  <p class="entry-authors">Li, Y., Xue, Z., <b>Patel, Y.</b>, Regier, J.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/neurips.png' | relative_url }}" alt="NeurIPS logo">
  <p class="entry-title"><a href="https://www.mlsb.io/papers_2022/RL_Boltzmann_Generators_for_Conformer_Generation_in_Data_Sparse_Environments.pdf" target="_blank" rel="noopener">RL Boltzmann Generators for Conformer Generation in Data-Sparse Environments</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/clean_idp_rl" target="_blank" rel="noopener">code</a>)</span> <span class="entry-link">(<a href="{{ '/static/files/posters/RL_Boltzmann_Generators_for_Conformer_Generation_in_Data_Sparse_Environments_Poster.pdf' | relative_url }}" target="_blank" rel="noopener">poster</a>)</span></p>
  <p class="entry-venue">NeurIPS Machine Learning in Structural Biology (MLSB) Workshop, 2022</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Tewari, A.</p>
</div>

<div class="entry-block has-logo">
  <img class="logo" src="{{ '/static/images/logos/neurips.png' | relative_url }}" alt="NeurIPS logo">
  <p class="entry-title"><a href="https://ml4physicalsciences.github.io/2022/files/NeurIPS_ML4PS_2022_155.pdf" target="_blank" rel="noopener">Scalable Bayesian Inference for Finding Strong Gravitational Lenses</a> <span class="entry-link">(<a href="https://github.com/prob-ml/bliss" target="_blank" rel="noopener">code</a>)</span> <span class="entry-link">(<a href="{{ '/static/files/posters/Scalable_Bayesian_Inference_for_Finding_Strong_Gravitational_Lenses_Poster.pdf' | relative_url }}" target="_blank" rel="noopener">poster</a>)</span></p>
  <p class="entry-venue">NeurIPS Machine Learning and the Physical Sciences Workshop, 2022</p>
  <p class="entry-authors"><b>Patel, Y.</b>, Regier, J.</p>
</div>

</section>

<section class="part" id="patents">
<h2 class="part-title">Patents <span class="num" aria-hidden="true">III</span></h2>

<div class="entry-block">
  <p class="entry-title">Importance Sampling and Rate Estimation in Large-Scale Computer Systems</p>
  <p class="entry-venue">US Patent App., Patent Pending, 2026</p>
  <p class="entry-authors">A Sinha, P Khandelwal, G Wang, I Lemhadri, R Luger, <b>Y Patel</b>, E Christophe.</p>
</div>

<div class="entry-block">
  <p class="entry-title">Holographic Calling for Artificial Reality</p>
  <p class="entry-venue">US Patents <a href="https://patents.google.com/patent/US11461962B1/en" target="_blank" rel="noopener">11,461,962</a> (2022), <a href="https://patents.google.com/patent/US12099327B2/en" target="_blank" rel="noopener">12,099,327</a> (2024), and <a href="https://patents.google.com/patent/US12554221B2/en" target="_blank" rel="noopener">12,554,221</a> (2026)</p>
  <p class="entry-authors">AP Pozo, J Virskus, G Venkatesh, K Li, SC Chen, A Kumar, R Ranjan, BK Cabral, SA Johnson, W Ye, MA Snower, <b>Y Patel</b>.</p>
</div>
</section>

<section class="part" id="mentoring">
<h2 class="part-title">Mentoring <span class="num" aria-hidden="true">IV</span></h2>

<p class="part-intro">During my PhD, I have also had the opportunity to mentor the following fantastic undergraduate and master's students on their theses and research projects.</p>

<div class="entry-block">
  <p class="entry-title"><a href="https://guyangcao.github.io/" target="_blank" rel="noopener">Guyang (Kevin) Cao</a></p>
  <p class="entry-authors">Next step: Ph.D. in Computer Science at University of Wisconsin-Madison</p>
  <p class="entry-venue"><a href="https://www.ambujtewari.com/theses/Kevin_Cao_Undergraduate_Thesis_2024.pdf" target="_blank" rel="noopener">Honors Thesis</a>, 2023-24</p>
  <p class="entry-venue">Undergraduate Research Program in Statistics, 2023</p>
  <p class="entry-authors"><a href="https://openreview.net/pdf?id=WavglEUVTR" target="_blank" rel="noopener">Non-parametric Conformal Distributionally Robust Optimization</a></p>
</div>

<div class="entry-block">
  <p class="entry-title"><a href="https://www.linkedin.com/in/zhiwei-xue-280b84256/" target="_blank" rel="noopener">Zhiwei Xue</a></p>
  <p class="entry-authors">Next step: Ph.D. in Computer Science at National University of Singapore</p>
  <p class="entry-venue">Undergraduate Research Program in Statistics, 2023</p>
  <p class="entry-authors"><a href="https://ml4astro.github.io/icml2023/assets/37.pdf" target="_blank" rel="noopener">Diffusion Models for Probabilistic Deconvolution of Galaxy Images</a></p>
</div>

<div class="entry-block">
  <p class="entry-title"><a href="https://www.linkedin.com/in/yuhang-li-/" target="_blank" rel="noopener">Yuhang Li</a></p>
  <p class="entry-authors">Next step: Master's in Computer Science at University of Illinois, Urbana-Champaign</p>
  <p class="entry-venue">Undergraduate Research Program in Statistics, 2023</p>
  <p class="entry-authors"><a href="https://ml4astro.github.io/icml2023/assets/37.pdf" target="_blank" rel="noopener">Diffusion Models for Probabilistic Deconvolution of Galaxy Images</a></p>
</div>

<div class="entry-block">
  <p class="entry-title"><a href="https://www.linkedin.com/in/zhongzheng1999/" target="_blank" rel="noopener">Zhong Zheng</a></p>
  <p class="entry-authors">Next step: Master's in Computational Data Science at Carnegie Mellon University</p>
  <p class="entry-venue">Undergraduate Research Program in Statistics, 2023</p>
  <p class="entry-authors">Atomic Maps Reconstruction for Cryo-EM Data with Continuous Heterogeneity</p>
</div>
</section>

<section class="part" id="projects">
<h2 class="part-title">Highlighted Projects <span class="num" aria-hidden="true">V</span></h2>

<p class="part-intro">Outside of my formal research projects, I still enjoy spinning up miscellaneous coding projects. Here are some highlights.</p>

<div class="entry-block">
  <div class="entry-head"><p class="entry-title"><a href="https://yashpatel5400.github.io/intertect/" target="_blank" rel="noopener">Intertect: Learn Computer Architecture</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/intertect" target="_blank" rel="noopener">code</a>)</span></p><span class="entry-date">Aug 2018 – Nov 2018</span></div>
  <p class="entry-authors">Interactive exercises that guide you through building a MIPS processor in JavaScript, accessible to all technical backgrounds.</p>
</div>

<div class="entry-block">
  <div class="entry-head"><p class="entry-title"><a href="https://ypatel.io/files/winograd.pdf" target="_blank" rel="noopener">Winograd Neural Operators</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/mcufno/" target="_blank" rel="noopener">code</a>)</span></p><span class="entry-date">Mar 2024 – Apr 2024</span></div>
  <p class="entry-authors">Uses Winograd convolutions to compute the kernel integral in neural operators efficiently enough for edge devices, running roughly 33% faster than FFT-based alternatives on PDE benchmarks.</p>
</div>

<div class="entry-block">
  <div class="entry-head"><p class="entry-title"><a href="http://yashpatel5400.github.io/files/light_transport_mis.pdf" target="_blank" rel="noopener">Multiple Importance Sampling in Light Transport</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/raytrace-montecarlo" target="_blank" rel="noopener">code</a>)</span></p><span class="entry-date">Oct 2021 – Jan 2022</span></div>
  <p class="entry-authors">Implements multiple importance sampling for light transport in a C++ ray tracer, with a brief theoretical look at Metropolis MCMC techniques.</p>
</div>

<div class="entry-block">
  <div class="entry-head"><p class="entry-title"><a href="https://github.com/yashpatel5400/agoric-sdk/commit/99fe4a4da207372cd70a6ec291dc36002974484f" target="_blank" rel="noopener">Chainlink Price Aggregation for Agoric</a> <span class="entry-link">(<a href="https://github.com/yashpatel5400/agoric-sdk/commit/99fe4a4da207372cd70a6ec291dc36002974484f" target="_blank" rel="noopener">code</a>)</span></p><span class="entry-date">Aug 2021</span></div>
</div>
</section>

<section class="part" id="miscellaneous">
<h2 class="part-title">Miscellaneous <span class="num" aria-hidden="true">VI</span></h2>

<p class="part-intro">Outside of research and programming, I really enjoy <a href="https://www.goodreads.com/user/show/83094203-yash-patel" target="_blank" rel="noopener">reading</a>, <a href="{{ '/blog/' | relative_url }}">writing</a>, and lifting! Here are my current numbers (and slightly outdated videos):</p>

<div class="lifting-stats">
<div class="lift-card">
<a class="lift-link" href="https://drive.google.com/file/d/1MW1FPgOHLkocXe7WWg0xKQ-sfgv1J--M/view?usp=drive_link" rel="noopener" target="_blank">
<div class="lift-circle">
<img alt="Bench press icon" src="{{ '/static/images/timeline/bench.png' | relative_url }}"/>
<span class="lift-number">230</span>
</div>
<div class="lift-label">Bench</div>
</a>
</div>
<div class="lift-card">
<a class="lift-link" href="https://drive.google.com/file/d/12F486JD9CegwHDFYiVF3EKkUhkD06clw/view?usp=drive_link" rel="noopener" target="_blank">
<div class="lift-circle">
<img alt="Squat icon" src="{{ '/static/images/timeline/squat.png' | relative_url }}"/>
<span class="lift-number">335</span>
</div>
<div class="lift-label">Squat</div>
</a>
</div>
<div class="lift-card">
<a class="lift-link" href="https://drive.google.com/file/d/1SmRCJTjZZL7kgcg5ELpkQqovh_yXwEI2/view?usp=drive_link" rel="noopener" target="_blank">
<div class="lift-circle">
<img alt="Deadlift icon" src="{{ '/static/images/timeline/deadlift.png' | relative_url }}"/>
<span class="lift-number">515</span>
</div>
<div class="lift-label">Deadlift</div>
</a>
</div>
<div class="lift-card">
<a class="lift-link" href="https://drive.google.com/file/d/1AHlMCPRxBO28mJGfPC3YFpm7nGR5ewRp/view?usp=sharing" rel="noopener" target="_blank">
<div class="lift-circle">
<img alt="Pull-ups icon" src="{{ '/static/images/timeline/pull-ups.png' | relative_url }}"/>
<span class="lift-number">+120</span>
</div>
<div class="lift-label">Pull-up</div>
</a>
</div>
</div>
</section>

</div>
</div>
