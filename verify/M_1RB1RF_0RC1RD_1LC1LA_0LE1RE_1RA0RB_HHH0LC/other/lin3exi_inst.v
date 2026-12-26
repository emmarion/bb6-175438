(* lin3exi_inst (exploration): the real levels behind the laws: 148 (LEAN2 half of root_any), 704 (child, C = 1 mod 4, about 10.04 X) and 1124 (child, C = 3 mod 4, about 9.08 X) for the lean law.
   Each is the ROOT STEP at that level from the machine standing at the root row (atRoot); no level is proved here. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia Bool.
From L3 Require Import lin3r_rules lin3e221_loop lin3e671_law.
From L3 Require lin3e786_fields lin3xe3_root lin3xe3_sanity lin3xe4_miss lin3exi_root lin3exi_bottom lin3exi_step lin3exi_l704 lin3exi_l1124.
Local Open Scope nat_scope.
Local Opaque rootDate lin3xe3_root.lean2Bottom lin3exi_root.leanBottom.
Lemma miss_148 : lin3xe4_miss.missT 148 lin3xe3_sanity.date=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma facts_148 : rootDate 148 mod 4=3 /\ lin3xe3_root.lean2Band 148.
Proof.
 destruct (lin3xe4_miss.miss_ok 148 lin3xe3_sanity.date ltac:(lia) miss_148) as (V & _ & _ & _ & B). split;[|exact B].
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. vm_compute. reflexivity.
Qed.
Theorem root_148 n U c : level n=148 -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3xe3_root.lean2Bottom 148 U) dst.
Proof. intros E A. exact (lin3exi_step.root_148 n U c E (proj1 facts_148) (proj2 facts_148) A). Qed.
(* the two bands exclude each other: 148's step is NOT an instance of root_leanU *)
Lemma lean2_not_roomy k : 7<=k -> lin3xe3_root.lean2Band k -> ~lin3exi_root.roomy k.
Proof. intros K B (_ & R). pose proof (lin3exi_step.lean2_over k K B). lia. Qed.
Lemma refused_148 : lin3exi_levels.bandT 148 lin3xe3_sanity.date=false. Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma lean_at n U c k : level n=k -> 7<=k -> rootDate k mod 2=1 -> lin3exi_bottom.leanBand k -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3exi_root.leanBottom k U) dst.
Proof. intros <- K O B A. exact (lin3exi_root.root_leanU n U c K O (lin3exi_bottom.band_roomy _ K B) A). Qed.
Lemma odd_704 : rootDate 704 mod 2=1.
Proof. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,(proj1 lin3exi_l704.level_704). vm_compute. reflexivity. Qed.
Lemma three_1124 : rootDate 1124 mod 4=3.
Proof. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,(proj1 lin3exi_l1124.level_1124). vm_compute. reflexivity. Qed.
Lemma odd_1124 : rootDate 1124 mod 2=1.
Proof. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,(proj1 lin3exi_l1124.level_1124). vm_compute. reflexivity. Qed.
Theorem root_704 n U c : level n=704 -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3exi_root.leanBottom 704 U) dst.
Proof. intros E A. exact (lean_at n U c 704 E ltac:(lia) odd_704 (proj1 (proj2 lin3exi_l704.level_704)) A). Qed.
Theorem root_1124 n U c : level n=1124 -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3exi_root.leanBottom 1124 U) dst.
Proof. intros E A. exact (lean_at n U c 1124 E ltac:(lia) odd_1124 (proj1 (proj2 lin3exi_l1124.level_1124)) A). Qed.
