From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e233_train lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e366_train lin3e401_scale lin3e41_tow lin3e529_install lin3e605_rows lin3e605_split lin3e611_tail lin3e611_train lin3e613_leaf lin3e93_sweep lin3e9_inv lin3e9_ret lin3r_round lin3r_rules lin3s3_ret.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e41_tow lin3e223_place lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e366_train lin3e20_asc lin3e529_install lin3e605_split lin3e401_scale lin3e233_mark lin3e233_train lin3e93_sweep lin3e605_rows lin3e611_train lin3e611_tail lin3e613_leaf.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e276_trail.left_labels lin3e276_enter.measured_child bigToken coin forecast.
Theorem restore_positive ds ss r s n l e b u c dst :
 let p:=paySize u (b mod 4) in 64<=u-2 ->
 scales3 (child_size ds) (e-2) ->
 far_scale (sizeD (child_size ds) (e-2)) (farSize true u) ->
 (Z.of_nat b<=p4 (z3 (child_size ds) (e-2)))%Z -> b mod 4<>0 -> c -[tm]->* dst ->
 keptRows ds ss r s n l e b true u c dst ->
 exists v Bs, (p4 (S (S (p+sizeD (child_size ds) (e-2))))<=Z.of_nat v)%Z /\ ge2 Bs /\
 c -[tm]->+ behindV (endSize (sizeD (child_size ds) (e-2)) p) (ls l (btoks Bs)) v /\
 forall R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l p Min Scale Size Top Case Path T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Leaf).
   destruct (positive_leaf u (S (Pnx (dP d))) e b c _ _ _ Min Scale Size Top Case Path Leaf)
     as (v & Price & Run).
   exists v,Bs. refine (conj Price (conj Y (conj Run _))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) Min Scale Size Top Case Path T) as (v & Us & Price & Ge & Run & A).
   exists v,(Us++Bs). split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
