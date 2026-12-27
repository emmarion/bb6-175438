(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi e101_to_e121_lev e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e200_to_i39_walk
 e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e229_to_e549_four e232_to_e493_land e259_to_i38_budget e27_to_e28_merge e331_pack_to_pack
 e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e491_to_e706_join
 e51_to_e93_frz e687_to_x04_spent e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill
 e758_to_i03_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life
 f11_to_f80_f12_child f14_to_v07_marg f14_to_v16_word f15_to_w59_price h94_to_x28_fser i05_to_w59_pinchs m1_to_m2_reent v16_to_xt6_lser.
From L3 Require lin3xt6_route.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xp0_three.
(* The series and the register's pass of the pinch's CrossThree with a lean head. The room is asked at the closing gap g itself (headFits or exactRoom at
   g), not in the six-gap as in lin3v09_site.roomGuard. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk.
Local Opaque trailIndex measured.
Theorem three_series_strip n q g :
 let k:=level n in let m:=S n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree -> headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g ->
 lin3v21_three.leanHead n h t ->
 (L6K k<=g)%N ->
 (seriesT k (lin3v21_three.leanGap k (i0K k+(a-2)) t g) t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
  (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z) /\
 1<=u /\ 2*t+2*u<=cntA m false+2 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros ka m t h a u Room Room2 Stop Guard Lh Pay.
 unfold lin3v21_three.leanHead in Lh. cbv zeta in Lh. fold m ka u in Lh.
 unfold lin3f01_trail.headFits in Guard. cbv zeta in Guard. fold m ka u in Guard.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,I0,E,J.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 destruct (index_facts ka k 2 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 change (k+2) with h in A4,Xa,Ei. fold a in A4,Xa,Ei.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ii:i=j+2) by lia.
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q).
 { rewrite J. exact (lin3e699_guard.meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i' c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (J1 j (2+d) ltac:((clear - d; lia)) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J a d j; lia))) as B0.
 change (S (2+d)) with (2+S d) in B0.
 pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 pose proof (lin3e134_tok.Yq_pos ka K j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J a d j;lia))) as Yp.
 rewrite <-Ii in A0,A1. change (S d) with t in A0,B0.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;(clear - A4 Ei J a d i j;lia)).
 assert (Low:(160*1021*lin3e699_pin.measured ka q<2^pK ka<=5*256*1021*lin3e699_pin.measured ka q)%Z).
 { unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i0K ka+a+2*u+leftCount m)
   by (unfold firstIndex,origin in Xa;(clear - A4 Ei J L a h i j k ka m u;lia)).
 pose proof (align_last m i u ltac:(unfold i;(clear - A4 Ei J L a h i j k ka m u;lia))) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (T1:1<=t) by (unfold t;(clear - d; lia)).
 split;[|split;[exact Up|split;[unfold firstIndex,origin in Xa;unfold j,firstIndex,origin in Ii;unfold t,d;lia|
   split;[exact A4|split;[exact Xa|exact N]]]]].
 destruct u as [|v] eqn:Eu;[(clear - Up i ka m t;lia)|]. replace (S v-1) with v in * by (clear - A4 a;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by (clear - A0 A4 B0 Low U a d i j ka t;lia).
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Exp:expOK i (t+1)) by (unfold expOK,t in *;(clear - A4 Ei J T1 a d i j;lia)).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK,t in *;(clear - Exp d i;lia)))).
   replace (t+1) with (2+d) by (unfold t;(clear - d;lia)). lia. }
 destruct Lh as (Ns & Tg).
 destruct (firstTag ka (tailOffset m) (tailSeed m) v) as [p|] eqn:Tp;[|exfalso;exact (Tg eq_refl)].
 assert (Rm:firstRoom ka (tailOffset m) (tailSeed m) v t \/ lin3v09_head.exactRoom ka i t g).
 { destruct Guard as [G1|G1];[left;exact G1|right].
   exact G1. }
 unfold lin3v21_three.leanGap.
 exact (plan_seriesT ka _ _ v i t g p K B D ltac:(clear - Ct Ns ka m t;lia) Tp Rm H Exp Pay C).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e35_kap.P0K lin3e83_law.pK.
Theorem three_pinch_strip n q Fb g cr R Rr src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g -> lin3v21_three.leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 tailAt n (Lres m Fb) h a t g R src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m
   (fun e=>lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (sweep_size m+3*PK k+9+u*(PK k+3)+t)
     (lin3e105_skel.rN (cr-bneed p)) e) (den Rr) dst.
Proof.
 intros m k t h a u p gl Ev Two Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc (Clo & Chi) HR Start.
 pose proof (residue_one m Fb) as Res.
 assert (K:3<=k) by (unfold k,level;lia).
 assert (O:Nat.odd m=true) by (unfold Nat.odd;rewrite Ev;reflexivity).
 destruct (three_series_strip n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N).
 fold m k t h a u in Ser,T14,Sm,U1,A4,Xa,N. fold gl in Ser.
 unfold tailSeed in Ser. rewrite Ev,Two in Ser. change (2*2-1+1) with 4 in Ser.
 destruct (pair_pinch n Fb h a t g R src Ev Two A4 Xa N Start)
   as (mid & gz & P0 & Gz & W0 & G0 & n0 & Rp0 & Span & Run0).
 fold m k in Gz,Run0.
 destruct (pair_index n h a A4 Xa N Two) as (_ & _ & Li). fold m k in Li.
 rewrite Li in Gz.
 pose proof (gap_broad m gz Ev) as Gb. cbv zeta in Gb.
 replace (m+3) with k in Gb by (unfold m,k,level;lia). specialize (Gb Gz).
 destruct (pair_cap m Ev Two) as (X5 & T5). change (S m+2) with k in X5,T5.
 set (i:=i0K k+(nnL m-3)) in *.
 assert (R5:rOK 5) by (unfold rOK;lia).
 assert (R8:rOK 8) by (unfold rOK;lia).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 pose proof (snugR_mono 5 8 k KV 1 _ 1 _ ltac:(lia) (swept_start m Fb O Res)) as D0.
 pose proof (pinch_size m) as Sz. change (S m+2) with k in Sz.
 set (q0:=sweep_size m) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 pose proof (count_smallO false n) as Cs. fold m k in Cs.
 assert (Ub:u<=P0K k) by lia. assert (Tb:t<=P0K k) by (clear - Big Cs Room2 k m t;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { unfold PK. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 destruct (first_unit 8 k q0 (sweptC m Fb) (N.of_nat gz) R8 K ltac:(clear - Big Sz k q0;lia) ltac:(clear - Big Cl PKe Sz k q0;lia) D0 Gb) as (d1 & E1 & F1).
 destruct (marks_read 8 k i (q0+PK k+2) _ d1 R8 K X5 T5 ltac:(clear - Big PKe Sz k q0;lia) ltac:(clear - Big Cl PKe Sz k q0;lia) F1) as (d2 & V2 & F2).
 destruct (series_walkT 8 k _ t 4 u _ R8 K Ser true (q0+PK k+2+5) d2 ltac:(clear - Big PKe Sz k q0;lia) ltac:(clear - Big Cl Cs Mu PKe Room2 Sz k m q0 t u;lia) F2)
   as (d3 & w1 & obj & len & Step & Ph & I & Eq).
 set (b:=lastSide true u) in *.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. clear - Big PKe k;lia. }
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z) by (clear - B1 Lr gl k;lia).
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:(clear;lia)) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;lia).
   split;[(clear - B1 B2 Clo Pg T14 Up a k p t;lia)|]. rewrite gap_res by (clear - Pg a k t;lia). exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear - k;lia)).
 assert (Lim:w1+p+6<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. (clear - Big Cl Cs I Mu Mu4 N Room2 Sq Sz U4 h k m q0 t u; nia). }
 assert (Qc2:w1+p+6<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. (clear - Big Cl Cs I Lim Mu Mu4 N PKe Room2 Sq Sz UPe h k m p q0 t u; nia). }
 assert (Bq:forall x,x<=w1+p+6 -> (lin3e111_marg.BQ x<=p4 (P0K k))%Z).
 { intros x Hx. exact (small_cost (P0K k) x ltac:(clear - Big k;lia) ltac:(clear - B1 B2 Clo Hx Qc2 Up k p;lia)). }
 pose proof (lin3e17_law.LpN_Z p) as Lz. rewrite <-p4_eq,lin3e213_train.fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k;lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k;lia))) as Cu.
 pose proof (Bq w1 ltac:(clear - p;lia)) as Va. pose proof (Bq (2+w1) ltac:(clear - p;lia)) as Vb. pose proof (Bq (3+w1) ltac:(clear - p;lia)) as Vc.
 pose proof (Bq (2+w1+p) ltac:(clear - p;lia)) as Vd. pose proof (Bq (3+w1+p) ltac:(clear - p;lia)) as Ve.
 pose proof (Bq (2+w1+p+1) ltac:(clear - p;lia)) as Vf. pose proof (Bq (3+w1+p+1) ltac:(clear - p;lia)) as Vg.
 assert (X0:(0<=p4 (PK k))%Z) by (clear - B1 B2 k;lia).
 assert (Fin:exists d4 e,vend d3 true gl=Some d4 /\ vitemV d4 (Bword (PK k) cr)=Some e /\
   lin3e714_reserve.margin 9 (p4 (upperP k)) K1 0 (w1+p+5) (lin3e105_skel.rN (cr-bneed p)) e).
 { destruct b;cbn [phase_r] in Ph.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:((clear; lia)) X0 ltac:((clear - B1 B2 Up k; lia))
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe Sz U4 h k m q0 t u; lia))) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) KE 1 w1 d3 gl KV 1 (3+w1) ltac:(unfold lin3f10_guard.rOK;(clear; lia))
       ltac:((clear - B1 B2 Clo Up k p; lia)) ltac:((clear - Big I PKe Sz U4 h k m q0 t u; lia)) ltac:(discriminate) P9 ltac:((clear - B1 B2 Clo Lr Up Va gl k p; lia)) ltac:((clear - B1 B2 Cap Clo Gl1 Up gl k p; lia)) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) false (3+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;(clear; lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:((clear - Big I PKe Sz U4 Ub h k m q0 t u; lia)) ltac:(fold p;(clear - Lim k p; lia))
       ltac:(fold p;(clear - B1 Cp Lz Vc k p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up k p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up Ve k p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up Vg k p; lia)) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (3+w1+p+2) by (clear - p;lia). exact Mf.
   - pose proof (lin3e714_reserve.lift_reserve 8 _ (p4 (upperP k)) _ _ _ _ _ ltac:((clear; lia)) X0 ltac:((clear - B1 B2 Up k; lia))
       (lift_ok 8 (upperP k) w1 R8 ltac:(unfold upperP,Pnx;(clear - Big I Mu4 PKe Sz U4 h k m q0 t u; lia))) Ph) as P9.
     destruct (lin3f10_guard.end_r 9 (p4 (upperP k)) K1 0 w1 d3 gl KE 1 (2+w1) ltac:(unfold lin3f10_guard.rOK;(clear; lia))
       ltac:((clear - B1 B2 Clo Up k p; lia)) ltac:((clear - Big I PKe Sz U4 h k m q0 t u; lia)) ltac:(discriminate) P9 ltac:((clear - B1 B2 Clo Lr Up Va gl k p; lia)) ltac:((clear - B1 B2 Cap Clo Gl1 Up gl k p; lia)) eq_refl) as (d4 & E4 & M4).
     rewrite Gl2 in M4.
     destruct (lin3v16_word.frozen_dead 9 (upperP k) (PK k) true (2+w1) d4 cr
       ltac:(unfold lin3f10_guard.rOK;(clear; lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:((clear - Big I PKe Sz U4 h k m q0 t u; lia)) ltac:(fold p;(clear - Lim k p; lia))
       ltac:(fold p;(clear - B1 Cp Lz Vb k p; lia)) ltac:(fold p;(clear - B1 B2 Cu Lz Up k p; lia)) Bc ltac:(fold p;(clear - B1 B2 Clo Up Vd k p; lia)) ltac:(fold p;(clear - B1 B2 Chi Clo Up Vf k p; lia)) M4) as (e & E & Mf).
     exists d4,e. split;[exact E4|]. split;[exact E|].
     fold p in Mf. replace (w1+p+5) with (2+w1+p+3) by (clear - p;lia). exact Mf. }
 destruct Fin as (d4 & e & E4 & E & Mf).
 assert (E4':vobj d3 (lin3e51_sweepv.OA [] gl)=Some d4) by exact E4.
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E1:StepM _ (lin3e51_sweepv.objsV [lastA k gz]) _ _)
   (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V2)
   (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ E4') (vitemVM_ok _ _ _ E))))) as [Run Cost].
 destruct (Run _ _ Rp0 (Lpin m) n0 (den Rr 0inf)) as (W' & G' & t' & Rp' & X & EqM).
 cbv beta in X.
 rewrite lin3v21_three.end_obj,<-HR in X.
 rewrite <-!markers,<-(Eq R) in X.
 rewrite <-(read_full k i 4 (L6K k) _ K X5),<-as_A in X.
 assert (J:plan k (tailOffset m) (turnsLeft m h-1)<>[]).
 { intro C. apply (f_equal (@length _)) in C. rewrite plan_length in C. discriminate. }
 rewrite (reset_G k _ _ J) in Run0.
 exists (cfgS e W' (Lpin m) t' ([S0]^^(N.to_nat G') *> den Rr 0inf)).
 split;[exact (progress_trans _ _ _ _ P0 (progress_evstep_trans _ _ _ _ Run0 X))|].
 exists e,W',G',t'. split;[|split;[exact Rp'|split;[reflexivity|]]].
 - replace (q0+3*PK k+9+u*(PK k+3)+t) with (w1+p+5) by (unfold p;(clear - I k q0 t u;lia)). exact Mf.
 - refine (meter_move _ _ _ _ _ _ _ _ _ _ _ (Cost (ex_intro _ W0 (ex_intro _ G0 Rp0))) EqM).
   unfold meter,lin3e757_bound.span,lin3i08_pass.startMeter,m. rewrite Span. clear;lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e35_kap.P0K lin3e83_law.pK.
End lin3xp0_three.

Module lin3xs8_wcore.
(* This file speaks of the register only; no route or level enters.  The register's pass over a trail whose last gap is a wide one (lin3f11_walk.seriesW: the lifted and the full MergeFour stop), and that gap itself,
   for both head digits x (1 pinch, fold, line; 0 child) and both step relations (StepB). *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e111_marg lin3e714_reserve lin3f10_guard
 lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3f11_walk lin3e37_lean
 lin3e51_wakef lin3e708_shape lin3e213_train lin3e216_room lin3e223_place lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train lin3e93_sweep
 lin3xt6_core.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition leaveX r k (x:nat) (f:bool) q := if f then snugR r k KV x q 1 else snugR r k KE x q 1.
Definition tipX (x:nat) (f:bool) := match x with 0 => 3 | _ => tip f end.
Definition endX (x:nat) (f:bool) u := match x with 0 => offM f u | _ => if lastSide f u then 1 else 0 end.
Definition entryX r Y (x:nat) (b:bool) q c := if b then lin3e714_reserve.margin r Y K1 (1-x) q c else lin3e714_reserve.margin r Y KE x q c.
Lemma word_readX r k G n m o x f q s : x<=1 -> rOK r -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k ->
 emitted k G n m o -> phaseX r k x f q s -> exists d,lin3e93_sweep.vobj s (view k o)=Some d /\ leaveX r k x f (q+length (core k o)+tipX x f) d.
Proof.
 intros X R K Q C D F. destruct x as [|[|x]];[| |exfalso;clear -X;lia].
 - assert (F1:phaseM r k f q s) by (destruct f;exact F). destruct (word_readM r k G n m o f q s R K Q C D F1) as (d & E & A). exists d. split;[exact E|]. destruct f;exact A.
 - assert (F1:phase_r r k f q s) by (destruct f;exact F). destruct (word_read_r r k G n m o f q s R K Q C D F1) as (d & E & A). exists d. split;[exact E|]. destruct f;exact A.
Qed.
Lemma endX_step x f u : 1<=u -> endX x f (S u)+2=endX x (negb f) u+gainX x f.
Proof. intro U. destruct x;cbn [endX gainX];[exact (offM_step f u U)|]. rewrite nextSide. reflexivity. Qed.
Theorem wide_walkX r k G n t u os x : x<=1 -> rOK r -> 3<=k -> seriesW k G n t u os ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+1+offX x f u<=lin3e707_train.ceiling k+t -> phaseX r k x f q s ->
 let b:=lastSide f u in
 exists d w xs obj len,
  StepB s obj len d /\ leaveX r k x b w d /\ q+u*(PK k+3)<=w+1 /\ Forall (broad k) xs /\
  w+length xs+1+t=q+u*(PK k+3)+n+endX x f u /\
  (forall R,den (runsL k os R) 0inf=obj (lin3e9_inv.trailR (xs++[G]) (den R 0inf))).
Proof.
 intros X01 R0 K H. induction H as [m o M N D | t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *. rewrite offX_one in C.
   destruct (word_readX r k G n m o x f q s X01 R0 K Q ltac:(lia) D F) as (a & E & A).
   destruct (emission_counts _ _ _ _ _ D) as (_ & _ & L & I & xs & Y & B).
   rewrite Y,length_app in I. cbn [length] in I.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (Tp:tipX x f=2+endX x f 1) by (destruct x;cbn [tipX endX];[reflexivity|unfold tip,lastSide;destruct f;reflexivity]).
   assert (T1:endX x f 1<=1) by (destruct x;cbn [endX];[unfold offM;cbn;lia|destruct (lastSide f 1);lia]).
   exists a,(q+length (core k o)+tipX x f),xs,(wordSide k o),(lin3e107_cfold.olen [view k o]).
   split;[exact (wordB _ _ _ _ E)|]. split;[exact A|]. split;[lia|]. split;[exact B|]. split;[lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Y. reflexivity.
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (seriesW_bound _ _ _ _ _ _ H) as (Bd & U1).
   pose proof (endX_step x f u U1) as OS. pose proof (offX_step x f u U1) as OF.
   assert (G3:1<=gainX x f<=3) by (destruct x;cbn [gainX];[unfold gainM;destruct f;(clear;lia)|(clear;lia)]).
   assert (Ub:PK k+3<=u*(PK k+3)) by (rewrite <-(Nat.mul_1_l (PK k+3)) at 1;apply Nat.mul_le_mono_r;exact U1).
   destruct (whole_readX r k t m o x f q s X01 R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+(t-m)+gainX x f) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A) as (e & w & xs & obj & len & L & Uu & W0 & B & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepB_trans _ _ _ _ _ _ _ (wordB _ _ _ _ E) (StepB_trans _ _ _ _ _ _ _ (trainB _ _ _ V) L)) as P.
   exists e,w,xs. do 2 eexists. split;[exact P|]. split;[exact Uu|]. split;[unfold q1 in W0;(clear - G3 N W0;lia)|]. split;[exact B|]. split;[unfold q1 in I;lia|].
   intro R. rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.
Lemma wide_gapX r k x b w xs g Y s : x<=1 -> rOK r -> rOK (r+1) -> 3<=k -> 66<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> (p4 (PK k)<=Y)%Z -> (lin3xs6_rel.liftR r (Y) w) -> (p4 (P0K k)<=Z.of_N g<=64*Y)%Z -> leaveX r k x b w s ->
 exists d c,vtrain s (xs++[g])=Some d /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  entryX (r+1) Y x b (w+length xs+x-(if b then 1 else 0)+(if b then 0 else 1-x)) c d.
Proof.
 intros X01 R0 R1 K Q C Bx Yp Lf Gl L.
 assert (Cc:forall c,c=lin3f12_gap.resM b xs g -> c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2).
 { intros c ->. unfold lin3f12_gap.resM. destruct b;[destruct xs|];auto. }
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
 - destruct (lin3x04_pass.gap_entryM r k b w xs g Y s R0 R1 K Q C Bx Yp Lf Gl ltac:(destruct b;exact L)) as (d & V & M).
   exists d,(lin3f12_gap.resM b xs g). split;[exact V|]. split;[exact (Cc _ eq_refl)|]. unfold entryX. cbn [Nat.sub].
   destruct b;[replace (w+length xs+0-1+0) with (w+length xs-1) by lia|replace (w+length xs+0-0+1) with (w+length xs+1) by lia];exact M.
 - destruct (lin3i39_walk.gap_entryR r k b w xs g Y s R0 R1 K ltac:(lia) C Bx Yp Lf Gl ltac:(destruct b;exact L)) as (d & V & M).
   exists d,(lin3f12_gap.resM b xs g). split;[exact V|]. split;[exact (Cc _ eq_refl)|]. unfold entryX. cbn [Nat.sub].
   destruct b;[replace (w+length xs+1-1+0) with (w+length xs+0) by lia|replace (w+length xs+1-0+0) with (w+length xs+1) by lia];exact M.
Qed.
(* the whole pass: any side the register starts on, any head digit; it leaves on side b = the parity of the turns, wide gap read *)
Theorem wide_readX r k x f w0 t u n g os d0 :
 x<=1 -> (x=0 -> f=false) -> rOK r -> (rOK (r+1) /\ (r<=536870911)%Z) -> 3<=k -> seriesW k g n t u os -> 4<=u<=P0K k -> n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> phaseX r k x f w0 d0 ->
 let b:=lastSide f u in
 exists c obj len e,StepB d0 obj len e /\ (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  entryX (r+1) (p4 (upperP k)) x b (w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) c e /\
  (forall R,den (runsL k os R) 0inf=obj (den R 0inf)).
Proof.
 intros X01 Xf R0 (R1 & Rc) K Ser (U4 & Ub) Nb T8 (W0l & W0h) Gl D0 b.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;lia).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by lia.
 assert (Cl:lin3e707_train.ceiling k=16*(P0K k*P0K k)+128*P0K k+256).
 { unfold lin3e707_train.ceiling. rewrite Nat.pow_2_r. lia. }
 assert (O2:offX x f u<=2) by (destruct x;cbn [offX];[unfold offM;destruct (Nat.even u),f;(clear - Xf;lia)|(clear;lia)]).
 destruct (wide_walkX r k g n t u os x X01 R0 K Ser f w0 d0 W0l ltac:(lia) D0) as (d1 & w & xs & obj & len & Step & Lv & Wl & Bx & I & Eq).
 fold b in Lv.
 assert (Ob:endX x f u=match x with 0 => if b then 2 else 1 | _ => if b then 1 else 0 end).
 { destruct x;cbn [endX];[|reflexivity]. unfold b,lastSide. rewrite (Xf eq_refl). unfold offM. destruct (Nat.even u);reflexivity. }
 rewrite Ob in I.
 assert (E2:match x with 0 => if b then 2 else 1 | _ => if b then 1 else 0 end<=2) by (destruct x,b;(clear;lia)).
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z) by (apply compare_p4;lia).
 destruct (wide_gapX r k x b w xs g (p4 (upperP k)) d1 X01 R0 R1 K ltac:(clear - Big PKe U4 W0l Wl;lia) ltac:(clear - Big Cl E2 I Mu Nb PKe UPe W0h b;lia) Bx Up (lin3f14_child.lift_ok r (upperP k) w R0 ltac:(clear - Mu4 Rc UPe W0l Wl;lia)) Gl Lv) as (e & c & V & Cc & M).
 pose proof (StepB_trans _ _ _ _ _ _ _ Step (trainB _ _ _ V)) as Run.
 exists c. do 2 eexists. exists e. split;[exact Run|]. split;[exact Cc|]. split;[|intro R;rewrite (Eq R),markers;reflexivity].
 replace (w0+u*(PK k+3)+n-t+(if b then 0 else 1-x)) with (w+length xs+x-(if b then 1 else 0)+(if b then 0 else 1-x));[exact M|].
 destruct x as [|[|x]];[| |exfalso;clear -X01;lia];destruct b;(clear - Big I PKe U4 W0l Wl;lia).
Qed.
End lin3xs8_wcore.

Module lin3xs8_wroute.
(* The register's pass over a trail whose last gap is a wide one, for any route: the state before the older word (wide_route, even_entered) and its
   instance for the child (kid_entered). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_guard lin3e699_pin lin3e478_moves lin3e331_unit
 lin3f01_tight lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place
 lin3e20_zone lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site
 lin3e787_stop lin3e700_space lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child
 lin3e731_render lin3e136_foldv lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3xs8_wcore.
Local Opaque trailIndex measured.
Definition wideW {o n} (RT:Route o n) u t (b:bool) := rt_w RT+u*(PK (level n)+3)+t-(lin3h94_tail.tailSeedO o (S n)+1)+(if b then 0 else 1-rt_x RT).
Definition wideP {o n} (RT:Route o n) u t g (e:sst) := let b:=lastSide (rt_f RT) u in
 exists c,(c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\ entryX (rt_r RT+1) (p4 (upperP (level n))) (rt_x RT) b (wideW RT u t b) c e.
Theorem wide_route o n (RT:Route o n) Fb h a t g R :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 rt_land RT Fb h a t g R (wideP RT u t g) R.
Proof.
 intros m k u A4 Xa N T1 Sm U4 Ser Pay Cap.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (wide_readX (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t g _ d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Glo Pay k;lia) D0)
   as (c & obj & len & e & Step & Cc & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - exists c. split;[exact Cc|]. exact M.
 - exact (Eq R).
Qed.
Theorem even_entered o n Fb h a t g R src :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let b:=Nat.even u in
 Nat.even m=true -> lin3h94_tail.leftCountO o m=1 -> 4<=a -> 1<=t ->
 lin3f11_walk.seriesW k g t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3h94_fold.finalPlanO o n h)) ->
 2*t+2*u<=cntA m o+2 -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o ->
 4<=u -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 lin3h94_tail.tailAtO o n (Lres m Fb) h a t g R src ->
 exists dst qe c,src -[tm]->+ dst /\ qe+3=PK k+7+u*(PK k+3)+t /\ 64<=qe /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3e395_band.initial_width m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev One A4 T1 Ser Sm Xa N U4 Pay Cap At.
 destruct (wide_route o n (route_even o n Ev One) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap src At) as (dst & Run & (e & W & G & t' & (c & Cc & M) & Rest)).
 change (lastSide (rt_f (route_even o n Ev One)) (lin3h94_tail.turnsLeftO o (S n) h)) with b in Cc,M. fold m u in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO o m=2) by (unfold lin3h94_tail.tailSeedO;rewrite Ev,One;reflexivity).
 assert (Eq:wideW (route_even o n Ev One) u t b+3=PK k+7+u*(PK k+3)+t).
 { unfold wideW. fold m. rewrite Ts. change (rt_w (route_even o n Ev One)) with (PK (level n)+7). change (rt_x (route_even o n Ev One)) with 1. fold k. destruct b;lia. }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (large_scale k ltac:(unfold k,level;lia)) as (Big & _). assert (PKe:PK k=2*P0K k+2) by reflexivity.
 exists dst,(wideW (route_even o n Ev One) u t b),c. split;[exact Run|]. split;[exact Eq|]. split;[lia|]. split;[exact Cc|].
 exists e,W,G,t'. split;[|exact Rest]. exact M.
Qed.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e213_train lin3e93_sweep lin3e51_wakef
 lin3xt6_route.
Local Opaque headFits.
Local Transparent lin3f01_trail.headFits.
Theorem kid_entered n h a t g R Fb :
 let m:=S n in let k:=level n in let u:=lin3e705_end.turnsLeft m h in let b:=lastSide false u in
 7<=k -> k mod 4=0 -> 4<=a -> firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 lin3f11_walk.seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (lin3e706_single.finalPlan n h)) ->
 1<=t -> 4<=u -> 2*t+2*u<=cntA m false+2 -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 exists d w c obj len,
  lin3f79_base.StepOKL (lin3e112_join.scE m Fb) obj len d /\
  (if b then lin3e714_reserve.margin 18 (p4 (upperP k)) K1 1 w c d else lin3e714_reserve.margin 18 (p4 (upperP k)) KE 0 w c d) /\
  (c=lin3e105_skel.rN g \/ b=true /\ c=4+lin3e105_skel.rN g mod 2) /\
  w+2=PK k+4+u*(PK k+3)+t+(if b then 0 else 1) /\
  lin3e706_join.incoming m (tailSeed m+1) (trlG k g (lin3e706_single.finalPlan n h)) (lin3e706_single.rearRuns n h a t g R) 0inf=obj (den R 0inf).
Proof.
 intros m k u b K7 K4 A4 Xa N Ser T1 U4 Sm Pay Cap.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (wide_route false n (route_kid n K7 Ev Lc) Fb h a t g R A4 Xa N T1 Sm U4 Ser Pay Cap) as L.
 destruct L as (e & obj & len & Step & (c & Cc & M) & Eq).
 change (lin3h94_tail.turnsLeftO false (S n) h) with u in Cc,M.
 change (lastSide (rt_f (route_kid n K7 Ev Lc)) u) with b in Cc,M.
 assert (Ts:lin3h94_tail.tailSeedO false (S n)=1) by (change (tailSeed (S n)=1);unfold tailSeed;rewrite Ev,Lc;reflexivity).
 exists e,(wideW (route_kid n K7 Ev Lc) u t b),c,obj,len. split;[exact Step|]. split;[destruct b;exact M|]. split;[exact Cc|]. split;[|exact Eq].
 unfold wideW. rewrite Ts. change (rt_w (route_kid n K7 Ev Lc)) with (PK (level n)+4). change (rt_x (route_kid n K7 Ev Lc)) with 0. fold k. destruct b;(clear - T1 U4 k u;lia).
Qed.
End lin3xs8_wroute.

Module lin3xt6_three.
(* CrossThree with a lean head for every route: the pass over the trail (lean_route), its use at the machine's stop (three_route) and the exit
   (three_exit_route). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop.
Local Opaque trailIndex measured previousGaps.
Definition outW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+3)+3-(lin3h94_tail.tailSeedO o (S n)+1).
Definition outP {o n} (RT:Route o n) u t c (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (outW RT u t) c e.
Theorem lean_route o n (RT:Route o n) Fb h a t g cr R Rr :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk (2*PK k+3) cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 rt_land RT Fb h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed (2*PK k+3)))) Rr.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z).
   { assert (P0:(0<p4 (P0K k))%Z) by apply lin3e213_train.four_pos. lia. }
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   pose proof (Z.mul_div_le (tokJ k (i0K k+(a-2)+2) (t+2)-14) 3 ltac:(lia)) as Dv.
   assert (D0':(0<=(tokJ k (i0K k+(a-2)+2) (t+2)-14)/3)%Z) by (apply Z.div_pos;(clear - T14 k;lia)).
   split;[lia|]. rewrite gap_res by lia. exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_word (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ cr d0 X1 Xf R0 R1 K Ser ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Cs Sm T1 U4 k m u;lia) ltac:(clear - Tag m;lia) Sz ltac:(clear - Cap Gl1 Lr gl k;lia) Gl2 Bc Cw D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold outP,outW. fold k m. replace (rt_w RT+u*(PK k+3)+t+(2*PK k+3)+3-(lin3h94_tail.tailSeedO o m+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Import lin3e221_loop lin3r_rules lin3e134_tok lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e213_train lin3e93_sweep lin3e51_wakef
 lin3xt6_route.
Local Opaque headFits.
Local Transparent lin3f01_trail.headFits.
Theorem three_route n (RT:Route false n) q Fb g cr R Rr :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 let p:=2*PK k+3 in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
 headFits n h t \/ lin3v09_head.exactRoom k (i0K k+(a-2)) t g -> lin3v21_three.leanHead n h t -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 ->
 (p4 (P0K k)<=Z.of_N gl)%Z ->
 bchk p cr=true -> (p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k))%Z ->
 den R 0inf=itemV (Bword (PK k) cr) (den Rr 0inf) ->
 rt_land RT Fb h a t g R (outP RT u t (lin3e105_skel.rN (cr-bneed p))) Rr.
Proof.
 intros m k t h a u p gl Room Room2 Stop Guard Lh U4 Pay Cap Res3 Lr Bc Cw HR.
 destruct (lin3xp0_three.three_series_strip n q g Room Room2 Stop Guard Lh Pay) as ((Ser & T14) & U1 & Sm & A4 & Xa & N).
 exact (lean_route false n RT Fb h a t g cr R Rr A4 Xa N ltac:(unfold t;clear;lia) Sm U4 Ser T14 Cap Res3 Lr Bc Cw HR).
Qed.
Theorem three_exit_route n (RT:Route false n) q rear h' a t g R Fb :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in let h:=18+4*q+2 in let u:=turnsLeft m h in
 7<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 lin3f01_site.tailData n q rear CrossThree h' a t g R -> (L6K k<=g)%N ->
 h'=h /\ t=S d /\ rt_land RT Fb h' a t g R (outP RT u (S d) 3) (trailRuns (previousGaps k q) rear).
Proof.
 intros m k d h u K7 Last Stop Guard Lh Lr Room Room2 U4 TD Pay.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v16_threes.three_price n q s mm (PeanoNat.Nat.lt_le_incl _ _ K7) Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t. split;[reflexivity|]. split;[reflexivity|].
 unfold lin3xp0_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (lin3f15_child.older_item k _ O). }
 rewrite Ea.
 pose proof (three_route n RT q Fb g _ R O Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI) as T.
 cbv zeta in T. fold k m in T. rewrite Res in T. exact T.
Qed.
End lin3xt6_three.
