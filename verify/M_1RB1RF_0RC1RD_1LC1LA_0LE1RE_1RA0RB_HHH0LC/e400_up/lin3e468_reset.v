From L3 Require lin3e105_skel lin3e123_tg lin3e16_child lin3e20_zone lin3e237_value lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_peak lin3e258_scale lin3e259_index lin3e263_scheme lin3e287_limit lin3e287_orbit lin3e288_class lin3e288_group lin3e336_rows lin3e340_class lin3e346_margin lin3e346_reset lin3e38_up lin3e41_tow lin3e42_fast lin3e467_orbit lin3e467_six.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e237_value lin3e263_scheme lin3e259_index lin3e258_scale.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e336_rows lin3e42_fast lin3e257_peak lin3e257_forget lin3e346_margin lin3e346_reset lin3e287_orbit lin3e288_group lin3e467_orbit lin3e467_six lin3e287_limit lin3e105_skel lin3e123_tg lin3e16_child lin3e340_class.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token margin lin3e344_word.frozen_high lin3e257_gate.outR lin3e9_unit.KR lin3e227_upper.tollL lin3e257_gate.scaleR.
Lemma four_paid d z :
 LvD d -> RegA (dP d) -> residues d -> phaseR (snd z)=0 ->
 (forall j,j<4 -> valid_exit d (sizeTest d (atR d j z))) ->
 (sizeTest d (atR d 1 z)<=sizeTest d (atR d 3 z))%Z ->
 Reserve (dP d) (snd (atR d 4 z)).
Proof.
 destruct z as [r v]. intros D R B P H L. change (phaseR v=0) in P.
 pose proof (paid_margin _ _ _ _ D R B (H 1 ltac:(lia)) (H 2 ltac:(lia)) (H 3 ltac:(lia)) L) as M.
 pose proof (after_four d r v P M) as A.
 assert (T:phaseR (snd (atR d 3 (r,v)))=3) by (rewrite phase_at,P;reflexivity).
 exact (paid_fourth d _ T A).
Qed.
Local Opaque atR valid_exit row_paid sizeTest betweenD.
Theorem orbit_reserve d e s r u mode Q q j :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 clockAt Q=0 -> row_paid d r (brief s) q -> RegA (dP d) -> residues d ->
 q=4*j+4 -> Reserve (dP d) (snd (atR d q (r,brief s))).
Proof.
 intros D E K J H R B A C P Reg M Eq.
 assert (V:forall t,t<q -> valid_exit d (sizeTest d (atR d t (r,brief s)))).
 { intros t T.
   destruct (orbit d e s r u mode Q t D E K J H R B A C (fun i L=>P i ltac:(lia)))
     as (a & Y & F & _ & _ & Z0).
   pose proof (proj1 (proj1 (pay_split _ _) (P t T))) as Cap.
   set (p:=atR d t (r,brief s)) in *.
   rewrite (surjective_pairing p),<-Z0 in Cap |- *. exact (valid_size _ _ _ D Y F Cap). }
 rewrite Eq,join_visits.
 apply four_paid;try assumption.
 - apply phase_zero. exact (eq_trans (proj1 (proj2 A)) C).
 - intros i L. rewrite <-join_visits. apply V. lia.
 - rewrite <- !join_visits. exact (peak d _ (4*j+1) (4*j+3) (proj1 (proj2 D)) (input_nonneg _ _ _ D H R) ltac:(lia)).
Qed.
Local Open Scope Z_scope.
Lemma reserve_marker P G : margin P G -> mark (Pnx P) G.
Proof.
 intros [M H]. unfold mark,inGZ,rN. split;[lia|].
 rewrite child_power in H. replace (2*Z.of_nat (Pnx P)+5)%Z with (2*Z.of_nat (Pnx P)+4+1)%Z by lia.
 rewrite (Z.pow_add_r 2 _ 1) by lia. change (2^1)%Z with 2%Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (pc3 P+2)) ltac:(lia) ltac:(lia)).
 unfold FF in *. lia.
Qed.
