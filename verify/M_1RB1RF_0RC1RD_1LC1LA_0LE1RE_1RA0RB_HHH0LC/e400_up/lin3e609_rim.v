From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e233_train lin3e242_fall lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e366_train lin3e394_rows lin3e401_scale lin3e409_rows lin3e41_tow lin3e476_step lin3e529_install lin3e605_split lin3e609_leaf lin3e93_sweep lin3e9_inv lin3e9_ret lin3r_round lin3r_rules lin3s3_ret.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e41_tow lin3e223_place lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e366_train lin3e20_asc lin3e529_install lin3e394_rows lin3e605_split lin3e476_step lin3e609_leaf lin3e409_rows lin3e401_scale lin3e233_mark lin3e233_train lin3e242_fall lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e276_trail.left_labels lin3e276_enter.measured_child bigToken coin forecast.
Theorem restore_both ds ss r s n l e b bare u c :
 let p:=farSize bare u in let h:=height ds e p in
 scales3 (child_size ds) (e-2) -> 2<=u ->
 far_scale (sizeD (child_size ds) (e-2)) p ->
 (Z.of_nat b<=p4 (z3 (child_size ds) (e-2)))%Z ->
 deathCase bare b ->
 crossed_rows ds ss r s n l e b (right_at bare u) c ->
 exists v Bs, 3<=v /\ (p4 (S h)<=Z.of_nat v-2)%Z /\ ge2 Bs /\
 c -[tm]->+ exit4 h (ls l (btoks Bs)) v 0 0inf /\
 forall R P, gapsR Bs ([S0]^^(v-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat v)) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l p h Scale U Size Top Case T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Leaf).
   destruct (leaf_token bare u (S (Pnx (dP d))) e b c _ _ _ _ Scale U Size Top Case Leaf)
     as (v & Run & Low & Price).
   exists v,Bs. refine (conj Low (conj Price (conj Y (conj Run _)))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace (v-2) with (N.to_nat (N.of_nat v-2)) by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) Scale U Size Top Case T) as (v & Us & Low & Price & Ge & Run & A).
   exists v,(Us++Bs). split;[exact Low|]. split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split.
   + rewrite btoks_app,ls_app3. exact Run.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat v) R) X).
Qed.
