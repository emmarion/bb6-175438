From L3 Require lin3e41_tow lin3e42_fast lin3e549_error lin3e549_fee lin3e549_field lin3e566_stream lin3e570_slots lin3e630_seed lin3e634_seed lin3e635_phase lin3e635_ready.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e549_fee lin3e566_stream lin3e630_seed lin3e549_field lin3e549_error lin3e570_slots lin3e634_seed lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e635_phase lin3e635_ready.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque toRow lin3e549_weight.nextCore sendNext fromRow lin3e288_reserve.rich cycleCore.
Lemma odd_kept d r h :
 (2<=dlam d)%Z -> 3<=h -> h mod 2=1 -> keptAt d r h=paidGap d (anchor d r h).
Proof.
 intros L H M. destruct (odd_diag d r h L H M) as (_ & B & C & E).
 unfold keptAt,feeAt. rewrite B,C,E. reflexivity.
Qed.
Lemma odd_sent d r h G :
 (2<=dlam d)%Z -> 3<=h -> h mod 2=1 -> sentAt d r h G=toRow d (anchor d r h) G.
Proof.
 intros L H M. destruct (odd_diag d r h L H M) as (A & B & C & E).
 unfold sentAt,feeAt,savedAt. rewrite A,B,C,E. reflexivity.
Qed.
Local Opaque keptAt sentAt.
Lemma odd_exact d r h :
 RegA (dP d) -> 3<=h -> h mod 2=1 -> fourFund d r h ->
 next_input d r h=corrected d (anchor d r h) (keptAt d r h).
Proof.
 intros R H M A. pose proof (proj1 (proj2 (proj1 (proj1 (proj1 A h ltac:(lia)))))) as L.
 unfold next_input,corrected,deviation.
 rewrite (odd_sent d r (h+4) _ L ltac:(lia) (odd_plus _ M)),anchor_step by assumption.
 pose proof (odd_rich _ _ _ R A) as G.
 rewrite (odd_kept d r h L H M) in G |- *.
 rewrite (restored _ _ G),Z.sub_diag,Z.sub_0_r. reflexivity.
Qed.
Theorem odd_step d r h :
 RegA (dP d) -> 3<=h -> h mod 2=1 ->
 fourFund d r h -> fourFund d r (h+4) -> fourFund d r (h+4+4) ->
 next_input d r (h+4)=sendNext d (next_input d r h).
Proof.
 intros R H M A B C. pose proof (odd_ready d r h R H M A B) as U.
 pose proof (odd_ready d r (h+4) R ltac:(lia) (odd_plus _ M) B C) as V.
 rewrite (odd_exact d r h R H M A), (odd_exact d r (h+4) R ltac:(lia) (odd_plus _ M) B).
 rewrite (anchor_step d r h (proj1 (proj2 (proj1 U))) H) in V |- *.
 exact (corrected_step _ _ _ _ U V).
Qed.
