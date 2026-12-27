From L3 Require Import e110_to_h08_path e185_to_e650_third e246_to_i25_sizes e343_to_e695_law e38_to_e579_speed e409_to_h50_bridge e547_to_h17_limit
 e549_to_i12_two e585_to_e684_depth e586_to_e762_edge e589_to_e622_adj e685_to_e687_link.
From Coq Require Import List Arith Lia NArith ZArith.
Import lin3e586_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_inv lin3e93_sweep.
Import lin3e573_order lin3e584_row lin3e584_plan lin3e585_unit lin3e585_origin lin3e585_age lin3e579_speed lin3e9_inv lin3e591_orbit lin3e592_base
 lin3e592_gain lin3e591_adjust lin3e597_cut lin3e568_lead lin3e550_first lin3e537_cross lin3e685_cost lin3e687_link lin3e592_limit lin3e644_width
 lin3e644_row lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile amount capital lin3e641_seed.covers adjustment p4 accountAt.
Lemma amount_width k z : startDigits k z ->
 deep_div (S (rowIndex z)) (capital (profile k z) (amount k z)).
Proof.
 intro D. unfold startDigits in D. set (i:=S (rowIndex z)).
 pose proof (speed_room z) as H. fold i in H.
 assert (E:S (2*speed i-1)=2*speed i) by lia.
 pose proof (proj2 (width15 (2*speed i-1) _ _ D)
   ltac:(unfold digits;fold i;lia)) as B.
 apply Z.mod_divide in B;[|unfold mZ;apply Z.pow_nonzero;lia].
 unfold mZ in B. rewrite E in B. unfold deep_div. rewrite p4_eq. exact B.
Qed.
Theorem generated_facts k z a : 1<=z -> k=z+a+6 ->
 rowFacts k z (amount k z) a (adjustment z).
Proof.
 intros L E. assert (K:7<=k) by lia.
 pose proof (ready_all k z a (PeanoNat.Nat.lt_le_incl _ _ K) L (eq_sym E)) as Ready.
 destruct Ready as (Credit & Start & Link).
 destruct (full_link k z a _ (PeanoNat.Nat.lt_le_incl _ _ K) L (eq_sym E) (conj Credit (conj Start Link)) (le_n _))
    as (_ & _ & _ & _ & _ & _ & Lone & _).
 destruct Link as (P & U & J & W).
 change (totalR (accountAt k z)=capital (profile k z) (amount k z)) in W.
 split.
 - split.
   + destruct (lin3e685_cost.all_prices k z a (PeanoNat.Nat.lt_le_incl _ _ K) (eq_sym E)) as (_ & _ & _ & _ & B).
     replace (z+3) with (S (rowIndex z)) in B by (unfold rowIndex;lia).
     rewrite W in B.
     exact (conj eq_refl (conj eq_refl (conj eq_refl B))).
   + exact (conj (amount_width k z Start) (proj1 (proj1 (lone_range _ _ Lone)))).
 - split.
   + split;[split;[exact (proj1 (square_adjustment z))|apply Z.le_refl]|].
     exact (conj (adjustment_fifteen z) (start_div z)).
   + intros t V [B H].
     destruct (first_price k ltac:(lia)) as (x & X & _).
     destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
     pose proof (strict_limit k x y ltac:(lia) X Y ltac:(pose proof (far_price k x V X);lia)) as A.
     rewrite <-W. exact (account_offset k x y t z V X A B H).
Qed.
