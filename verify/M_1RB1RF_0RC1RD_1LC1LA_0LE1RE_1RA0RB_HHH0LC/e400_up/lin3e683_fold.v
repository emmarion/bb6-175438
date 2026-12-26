From BusyCoq Require Individual62.
From L3 Require lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e17_val lin3e233_pass lin3e426_train lin3e44_reach lin3e51_sweepv lin3e626_kind lin3e683_item lin3e683_rank.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e126_foldz lin3e131_foldw.
Import ListNotations.
From L3 Require Import lin3e51_sweepv lin3e683_rank lin3e136_foldv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.vmk lin3e93_sweep.vtrain lin3e93_sweep.vend vendV vfrzW lin3e133_foldv.vfrzV rank.
From L3 Require Import lin3e683_item lin3e44_reach lin3e233_pass lin3e426_train lin3e626_kind lin3e136_foldv.
Local Open Scope nat_scope.
Fixpoint countItems xs :=
 match xs with []=>0 | x::ys=>itemCount x+countItems ys end.
Theorem sweep_rank xs : forall s t,vsweepV s xs=Some t ->
 rank s+countItems xs<=rank t<=rank s+2*countItems xs+5*length xs.
Proof.
 induction xs as [|x xs IH];intros s t H;cbn [vsweepV] in H.
 - injection H as <-. cbn [countItems length]. lia.
 - destruct (vitemV s x) as [u|] eqn:E;[|discriminate].
   pose proof (item_rank _ _ _ E). pose proof (IH _ _ H). cbn [countItems length]. lia.
Qed.
Inductive rearItem (p:nat) : suffixKind -> vitem -> Prop :=
| trainItem b : rearItem p DeathTrain (VW (WO (ZO (lastObj p b))))
| bItem g : rearItem p PlainB (VW (WO (ZO (OB (S p) g))))
| vItem g : rearItem p FrozenV (VV (S p) g).
Theorem rear_matches p a x :
 rearItem p a x -> itemV x 0inf=suffix a p /\ S p<=itemCount x.
Proof.
 intros [b|g|g];split.
 - exact (eq_sym (tail_blank p b)).
 - cbn [itemCount objectCount lastObj]. rewrite dtsN_length. lia.
 - cbn [itemV itemW objZ objsV suffix]. rewrite zeros_blank. reflexivity.
 - cbn [itemCount objectCount]. lia.
 - cbn [itemV suffix]. rewrite zeros_blank. reflexivity.
 - cbn [itemCount]. lia.
Qed.
Local Transparent rank.
