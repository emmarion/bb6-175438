From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_middle lin3e233_train lin3e366_train lin3e401_scale lin3e107_cfold lin3e605_wake lin3e605_rear lin3e605_split lin3e476_step lin3e472_return lin3e611_train lin3e611_tail lin3e610_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e620_ceil lin3e621_contact lin3e612_contact lin3e621_fund lin3e621_train lin3e620_drop lin3e613_leaf.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sized_train u q e b c l a G :
 let p:=paySize u (b mod 4) in let z:=sizeD q (e-2) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z (farSize true u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> b mod 4<>0 ->
 fundedDrop q e b (right_at true u) c l a G ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v<=512*p4 (p+z))%Z /\
 c -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z U Scale Size Top Case (j & Cap & M & Before).
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D. fold z in D.
 pose proof (enough_train _ _ _ _ _ Scale M Size Top) as E.
 pose proof (cross_top _ _ _ b Scale M) as H.
 unfold p,paySize. destruct (Nat.eqb_spec (b mod 4) 1) as [One|Many].
 - set (w:=u-2) in *.
   assert (J:farSize true u=S w) by (unfold farSize,w in *;lia).
   rewrite J in Size,E,D. destruct Before as (W & n & g & R & Eq & _ & _ & L).
   destruct (sized_one z w _ W _ l n U Size E (eq_trans (crossed_residue _ _ _) One) R)
     as (T & B & m & RepT & T0 & Path).
   assert (Cost:pricedWake z w (KE,[],z,waiting z w (valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) T B m).
   { unfold pricedWake. cbn [clS]. rewrite Nat2N.id in T0.
     pose proof (proj1 (risk_limit w z ltac:(lia) ltac:(destruct Size as (_ & _ & A);lia))).
     replace (S w+S z) with (S (S (w+z))) in D by lia. rewrite !fourS in D.
     pose proof (four_pos (w+z)). rewrite !Nat2Z.inj_add in L. lia. }
   destruct (capped_large_one z w _ T B l m U Size E H RepT Cost) as (v & Price & Run).
   exists v. split;[exact Price|]. rewrite Eq. rewrite Nat2N.id in Path.
   unfold right_at,frozen_tail. replace (u-1) with (S w) by exact (eq_sym J).
   exact (evstep_progress_trans _ _ _ _ Path Run).
 - set (w:=farSize true u) in *.
   destruct (take_one q e w b c l _ j Scale Size Top ltac:(lia) M Before)
    as (dst & Path & W & B & m & _ & _ & R & Mass & Eq).
   assert (Cost:pricedWake z w (wakeState z w (valueD (e-2) (atOdd q a G)-Z.of_nat b)%Z) W B m).
   { unfold pricedWake. pose proof (proj2 (proj2 (risk_limit w z (proj1 Size)
       ltac:(destruct Size as (A & _ & F);lia)))).
     replace (w+S z) with (S (w+z)) in D by lia. rewrite fourS in D.
     fold z in Mass. pose proof (four_pos (w+z)). lia. }
   destruct (capped_large_train z w _ W B l m Size E H R Cost) as (v & Price & Run).
   exists v. split;[exact Price|]. rewrite Eq in Path. exact (evstep_progress_trans _ _ _ _ Path Run).
Qed.
