From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_cfold lin3e126_foldz.
Import ListNotations.
From L3 Require Import lin3e683_rank lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lval rank.
From L3 Require Import lin3e758_atom lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cash delta valid.
Lemma atom_cost s g t n :
 rank s<rank t -> atom s g t -> n<=16 -> expense s (n+N.to_nat g) t.
Proof.
 intros L [Low High] N. pose proof (cash_pos s). pose proof (cash_gain _ _ L).
 unfold expense. lia.
Qed.
Lemma plus_cost s a t b u :
 expense s a t -> expense t b u -> expense s (a+b) u.
Proof. unfold expense. lia. Qed.
Lemma train_cost hs s t : valid s -> vtrain s hs=Some t -> expense s (tlenN hs) t.
Proof.
 induction hs as [|h hs IH] in s |- *;intros V H;cbn [vtrain tlenN] in *.
 - injection H as <-. unfold expense. lia.
 - destruct (vmk s h) as [u|] eqn:B;[|discriminate].
   refine (plus_cost s _ u _ t (atom_cost s h u 6 _ (marker_atom _ _ _ V B) ltac:(lia)) (IH u _ H)).
   + pose proof (marker_rank _ _ _ B). lia.
   + exact (stay_valid _ _ _ _ V (StepOKC_mk _ _ _ B)).
Qed.
Lemma train_paid hs s t : valid s -> vtrain s hs=Some t -> valid t.
Proof. intros V H. exact (stay_valid _ _ _ _ V (vtrainC_ok hs s t H)). Qed.
Lemma end_cost s o g t n :
 valid s -> vend s o g=Some t -> n<=16 -> expense s (n+N.to_nat g) t.
Proof.
 intros V H L. pose proof (end_rank _ _ _ _ H).
 exact (atom_cost s g t n ltac:(lia) (end_atom _ _ _ _ V H) L).
Qed.
Lemma endV_cost s g t :
 valid s -> vendV s g=Some t -> expense s (10+N.to_nat g) t.
Proof.
 intros V H. pose proof (v_end_rank _ _ _ H).
 exact (atom_cost s g t 10 ltac:(lia) (endV_atom _ _ _ V H) ltac:(lia)).
Qed.
