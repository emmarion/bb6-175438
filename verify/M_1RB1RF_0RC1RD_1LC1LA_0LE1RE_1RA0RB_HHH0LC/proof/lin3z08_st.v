From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e22_to_e57_ev e25_to_e67_next e56_to_e71_step e56_to_e84_odd lin3zh_step.
From L3 Require lin3e23_val2.
Import lin3r_rules lin3e56_memo lin3e56_k3 lin3b2_rle.
Local Open Scope N_scope.
Definition G3 : N := Z.to_N (lin3e23_end.G0Z 242 3).
(* The start of level 3, written in runs. *)
Definition runs3 : rcfg :=
  (C, lmL (lTkA lv3), S1, memW 243 ++ (S0, G3) :: lin3e20_zone.runsA 242 (Some lin3e23_val2.Fb00_e2) lin3e25_far2.Xfar).
Lemma runs3_den : denote runs3 = lin3e25_far2.start3.
Proof.
  unfold runs3. rewrite (member_end 243) by (vm_compute; reflexivity).
  cbn [den]. rewrite lin3e20_zone.denA_some. reflexivity.
Qed.
Lemma run3 : steps BlankEnd 7873939 rc0 = runs3.
Proof. vm_cast_no_check (eq_refl runs3). Time Qed.
Theorem blank_start3 : c0 -[tm]->* lin3e25_far2.start3.
Proof. rewrite <- runs3_den, <- denote_rc0. exact (run_blank _ _ _ run3). Qed.
