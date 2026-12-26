From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e20_zone lin3e27_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e251_deposit lin3e251_action lin3e40_w4 lin3e38_lvl lin3e39_inst lin3e42_fast lin3e42_e3 lin3e38_sz lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pre4 ka := InvL (front4 ka) (ka+9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka).
Definition zone4 ka st := [lvOf (front4 ka) st].
Definition six4 ka := (6*lin3e0_fastphi.LpF (front4 ka))%N.
Definition waiting4 ka h : lst := ([],six4 ka,Some (N.of_nat h),None).
Lemma stored_eq ka h Rt : stored4 ka h Rt=runsZ (front4 ka) (zone4 ka (waiting4 ka h)) Rt.
Proof.
 unfold stored4. cbv zeta.
 replace (N.of_nat (6*Lp (front4 ka)+2)-2)%N with (six4 ka)
    by (unfold six4;rewrite lin3e0_fastphi.LpF_eq,LpN_eq;lia).
 reflexivity.
Qed.
Lemma train4_room ka e h :
 3<=ka -> front4 ka+front4 ka+6<=e -> (p4 e<=3*Z.of_nat h)%Z ->
 pre4 ka (waiting4 ka h).
Proof.
 intros K D H. set (P:=front4 ka) in *.
 assert (Q:S (S (S (S (S (S (P+P))))))<=e) by lia.
 pose proof (compare_p4 _ _ Q) as J. rewrite !fourS,p4plus in J.
 assert (R:RegA P) by exact (regA_PL ka 3 K).
 pose proof (A_big _ (proj1 R)) as A. rewrite <-p4_eq in A.
 assert (B:(4*M4K ka<=4^Z.of_nat P)%Z).
 { unfold M4K. change (PL ka 3) with P. lia. }
 split;[apply TrGL_nil|]. split;[reflexivity|]. split;[nia|].
 assert (U:(1024*(4^Z.of_nat P*4^Z.of_nat P)<=Z.of_N (N.of_nat h))%Z).
 { rewrite <-p4_eq. clear - A H J. nia. }
 exact (pos_room P (M4K ka) (N.of_nat h) R B U).
Qed.
