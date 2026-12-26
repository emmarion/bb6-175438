From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e230_cost lin3e233_mark lin3e233_train lin3e257_budget lin3e258_forecast lin3e25_body lin3e279_rows lin3e280_gap lin3e281_clear lin3e292_price lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3e422_light lin3e529_install lin3e605_split lin3e620_drop lin3e621_exit lin3e93_sweep lin3e9_inv lin3e9_ret lin3i14_e476_step lin3i14_e612_all lin3i14_e621_exit lin3r_round lin3r_rules lin3s3_ret.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_asc lin3e20_zone lin3e223_place lin3e233_mark lin3e233_train lin3e257_budget lin3e258_forecast lin3e279_rows lin3e280_gap lin3e281_clear lin3e366_train lin3e394_rows lin3e401_scale lin3e41_tow lin3i14_e476_step lin3e529_install lin3e605_split lin3e9_inv lin3e9_ret lin3r_round lin3s3_ret lin3e621_exit lin3i14_e621_exit lin3e620_drop lin3i14_e612_all lin3e422_light lin3e292_price lin3e25_body lin3e230_cost lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque thirdGap lin3e276_trail.left_labels lin3e276_enter.measured_child coin forecast bigToken exitForm exitRear.
Theorem restore_paid ds ss r s n l e b bare u c :
 let q:=child_size ds in let h:=sizeD q (e-2) in let rear:=snd (exitRear bare u h (b mod 4)) in
 scales3 q (e-2) -> 64<=u-2 ->
 far_scale h (farSize bare u) ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 light_rows ds ss r ->
 crossed_rows ds ss r s n l e b (right_at bare u) c ->
 Fin rear /\ exists v Bs dst, 1<=v /\ exitBand u h v /\ ge2 Bs /\
 c -[tm]->+ dst /\ exitForm (ls l (btoks Bs)) v rear dst /\
 forall R P, gapsR Bs ([S0]^^v *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *>
 denZ P (zoneT ds (cleared ds ss r (N.of_nat (v+2))) []) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l q h rear Scale U Size Top Light T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & a & m & X & Y & M & T).
 destruct t as [|f t].
 - destruct T as (-> & Leaf).
   pose proof (proj2 (read_child _ _ _ (Z.to_N (thirdGap (dP d) gf)) _ _ M)) as W.
   unfold light_rows,light in Light. cbn [brief] in Light. rewrite W in Light.
   pose proof (price_drop _ _ _ _ _ _ _ _ _ Scale Light Leaf) as Drop.
   destruct (all_payments bare u (S (Pnx (dP d))) e b c _ _ _ U Scale Size Top Drop)
     as (F & v & dst & Low & Price & Run & Exit).
   split;[exact F|]. exists v,Bs,dst. refine (conj Low (conj Price (conj Y (conj Run (conj Exit _))))).
   intros R P. unfold denZ. rewrite cleared_runs.
   replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ _ _ X).
 - set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' a m (ls l (btoks Bs)) Scale U Size Top Light T)
     as (F & v & Us & dst & Low & Price & Ge & Run & Exit & A).
   split;[exact F|]. exists v,(Us++Bs),dst. split;[exact Low|]. split;[exact Price|].
   split;[apply Forall_app;exact (conj Ge Y)|]. split;[exact Run|]. split.
   + rewrite btoks_app,ls_app3. exact Exit.
   + intros R P. rewrite lin3e9_ret.gapsR_app,(A R P).
     unfold denZ. rewrite !cleared_runs,(child_coin d r rs G g gf a m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (rebuild (f::t) z r' (N.of_nat (v+2)) R) X).
Qed.
