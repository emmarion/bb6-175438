(* lin3xe3_l148: LEVEL 148 from its entry (child over a MISSING root contact, LEAN2): lin3xe4's checked table with the tape law proved here. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From L3 Require lin3e671_law lin3xe4_l148 lin3xe3_line lin3x32_frame lin3i22_rear lin3v05_end.
Local Open Scope nat_scope.
Theorem onehundredfortyeight_from_entry (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 143 141 false (lin3v05_end.Wk 144 141) src ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry 144 141 dst.
Proof. intros Start Nx. exact (lin3xe3_line.lean2_line 143 141 lin3xe4_l148.table src Start Nx lin3xe4_l148.checked). Qed.
