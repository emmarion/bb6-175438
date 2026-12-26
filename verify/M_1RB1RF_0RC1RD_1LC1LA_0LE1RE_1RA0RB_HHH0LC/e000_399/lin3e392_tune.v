From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e40_w4 lin3e41_tow lin3e251_deposit lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_forget lin3e257_jump lin3e289_part lin3e267_law lin3e272_lift lin3e288_profile lin3e273_local lin3e391_top lin3e391_range lin3e392_lift lin3e392_paid lin3e41_fin lin3e93_sweep.
Local Open Scope nat_scope.
Definition tuned ka w := d4K ka (ka+9) (ka+10) w.
Lemma tune_budget cl P h c a b l M t u x i j k m v :
 let d:=mkLd cl P h c a b l M t u x 0 0 0 in
 let d':=mkLd cl P h c a b l M t u x i j k in
 top_budget d m v 4 -> top_budget d' m v 4.
Proof.
 intros d d' H.
 assert (E:moveR d=moveR d') by reflexivity.
 unfold top_budget,maximum in *.
 change (4-1) with 3 in *.
 change (jumpR d m v 3) with (atR d 3 (m,v)) in H.
 unfold atR in H. rewrite E in H. exact H.
Qed.
Lemma tune_four ka w m v :
 top_budget (highD ka) m v 4 -> top_budget (tuned ka w) m v 4.
Proof. apply tune_budget. Qed.
Lemma tune_jump ka w r v :
 jumpR (highD ka) r v 3 = jumpR (tuned ka w) r v 3.
Proof.
 assert (E:moveR (highD ka)=moveR (tuned ka w)).
 { cbv beta iota zeta delta [moveR scaleR localNext outR highD tuned d4K dlam dkap dP].
   reflexivity. }
 change (atR (highD ka) 3 (r,v)=atR (tuned ka w) 3 (r,v)).
 unfold atR. rewrite E. reflexivity.
Qed.
Lemma tuned_payment ka w e m y :
 let z:=jumpR (highD ka) m (empty_fields y) 3 in
 3<=ka -> frozenLifts (contactWidth ka) (ka+9) w (target ka 1) ->
 2*front4 ka+7<=e -> (p4 (S e)<=Z.of_nat y)%Z ->
 top_budget (highD ka) m (empty_fields y) 4 ->
 payable (tuned ka w) (fst z) (snd z).
Proof.
 intros z K L B Y H. unfold z. rewrite (tune_jump ka w).
 exact (paid_three (tuned ka w) e m y (lvg4_K ka K) (hres4_T ka K)
   (standard_regular ka 3 3 w 2 K) (fourth_gates ka w K L) B Y (tune_four ka w _ _ H)).
Qed.
