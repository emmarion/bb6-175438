From L3 Require lin3e221_loop lin3ex6u_base lin3exe_keep lin3w48_c_y01g_num lin3w48_c_y01h_level lin3xb7_level lin3xb7_onehundredtwentyfive lin3xf3_floor lin3xf3_level lin3y01h_cap lin3x32_frame lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3r_rules lin3y01h_cap lin3exe_keep.
(* lin3xf3_keep (by hand).  125's branch without the cap: cross_keep : it accepts every table lin3xb7_level.crossLine accepts (conv carries the table across), no side condition;
   again125 : 125's proved table, accepted (no new evaluation); onehundredtwentyfive_again : level 125 from its entry through the uncapped branch (the control). *)
Local Open Scope nat_scope.
Theorem cross_keep N r : lin3xb7_level.crossLine N r=true -> lin3xf3_level.crossLine N (conv r)=true.
Proof.
 intro H. unfold lin3xb7_level.crossLine,lin3xb7_level.baseX in H. repeat rewrite lazy_and in H. destruct H as (S0 & ((((A & B) & E) & F) & G)).
 unfold lin3xb7_level.tableX,lin3xb7_level.rowsX in G. repeat rewrite lazy_and in G. destruct G as (((((G1 & G2) & G3) & G4) & G5) & G6).
 destruct (lin3xf3_floor.sizes_floor _ _ _ _ _ _ _ (class_cap _ _ B) (proj1 (O.quo_range _)) G1 G2 G3) as (G2' & L).
 pose proof (class_keep _ _ B L) as B'.
 unfold lin3xf3_level.crossLine,lin3xf3_level.baseX. repeat rewrite lazy_and. split;[exact S0|].
 split;[split;[split;[split;[exact A|exact B']|exact E]|exact F]|].
 unfold lin3xf3_level.tableX,lin3xf3_level.rowsX. repeat rewrite lazy_and.
 exact (conj (conj (conj (conj (conj G1 G2') G3) G4) G5) G6).
Qed.
Definition again125 : lin3xf3_level.crossLine 121 (conv lin3xb7_onehundredtwentyfive.r125)=true := cross_keep _ _ lin3xb7_onehundredtwentyfive.table125.
Theorem onehundredtwentyfive_again (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 120 117 dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 121 119 false (lin3v05_end.Wk 122 119) dst.
Proof. intros Start Run En. exact (lin3xf3_level.cross_level 121 _ src dst0 Start Run En again125). Qed.
