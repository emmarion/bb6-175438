From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e257_budget lin3e258_forecast lin3e280_gap lin3e281_clear lin3e306_contact lin3e34_tr lin3e41_tow lin3e520_gaps lin3e537_drive lin3e9_inv lin3e9_ret lin3r_round lin3s3_ret.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e257_budget lin3e258_forecast lin3e280_gap lin3e281_clear lin3e20_asc lin3e537_drive lin3e520_gaps lin3e306_contact.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint refill ds ss r y : list lev :=
 match ds,ss with
 | d::t,s::z=>lvOf (dP d) (empty_row d r s (coin d r s))::
    refill t z (forecast d r (brief s)) y
 | _,_=>fresh y
 end.
Lemma refill_step d ds r rs G g gf ss y R P :
 let s:lst:=(rs,G,Some g,Some gf) in
 runsZ P (refill (d::ds) (s::ss) r y) R=
 restored (dP d) r rs (coin d r s) (runsZ (Pnx P) (refill ds ss (forecast d r (brief s)) y) R).
Proof. reflexivity. Qed.
Local Opaque lin3e276_enter.measured_child coin forecast.
Theorem unwind_contact ds ss r s n l Rt dst C x v :
 pending ds ss r s n l Rt dst C x v ->
 contact_info C x v /\
 exists Bs, ge2 Bs /\ dst=contact_at C x v (ls l (btoks Bs)) (den Rt 0inf) /\
 forall y R P, gapsR Bs ([S0]^^(y-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *> denZ P (refill ds ss r y) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T.
 - destruct ss;[|contradiction]. destruct T as (_ & I & E). split;[exact I|].
   exists [bigToken s n]. split.
   + unfold ge2. constructor;[unfold bigToken;lia|constructor].
   + split;[exact E|]. intros y R P.
     pose proof (restore_row C r [] s n [bigToken s n] (N.of_nat y) R eq_refl) as A.
     replace (N.to_nat (N.of_nat y-2)) with (y-2) in A by lia.
     unfold restored in A. replace (N.of_nat y-2)%N with (N.of_nat (y-2)) in A by lia.
     exact A.
 - destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
   destruct T as (Bs & u & m & X & Y & M & T).
   set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' u m (ls l (btoks Bs)) T) as (I & Us & Ge & E & A).
   split;[exact I|]. exists (Us++Bs). split;[apply Forall_app;exact (conj Ge Y)|].
   split.
   + rewrite btoks_app,ls_app3. exact E.
   + intros y R P. rewrite lin3e9_ret.gapsR_app,(A y R (Pnx P)).
     unfold denZ,row. rewrite refill_step,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (runsZ (Pnx P) (refill t z r' y) R) X).
Qed.
