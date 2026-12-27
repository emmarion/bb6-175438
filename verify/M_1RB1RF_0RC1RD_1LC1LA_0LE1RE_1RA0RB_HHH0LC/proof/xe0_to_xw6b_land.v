(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d16_to_z07_low d28_to_d44_partial d40_to_r20_jumpc
 d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate e123_to_e707_start
 e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e227_to_e335_child e232_to_e493_land e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall e308_factor_to_test e331_pack_to_pack e33_to_e115_p10
 e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e56_to_e57_ev
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e708_to_e709_stage e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e72_to_e76_stop
 e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e758_to_i03_fold e774_to_xf2_cut e786_to_v10_fold e78_to_e79_pop
 e79_to_e455_front e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor e94_to_e134_era
 ex4_to_xv5_root f02_to_zq_fold f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i02_to_v14_face i04_to_v06_grow
 i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates v14_to_v15_turn v16_foldg_to_modes v16_to_xt6_lser v18_to_w43_level
 v20_to_xm9_room v21_cthree_to_cthree w22_to_xh1_guard w26_to_xt4_ohead w41_to_xt7_root.
From L3 Require lin3xe0_trail lin3xv8_fstep lin3xw6b_core.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xe0_site.
(* The site law of A CrossTwo stop in the late regime (counterpart of lin3f01_site.tail_two / lin3v09_site.tail_four_room).
   lateBand: R = 2^pK / (1021 measured) between 320320/69000 = 4.6423 and 14/3 = 4.6667. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val lin3xe0_step lin3xe0_trail.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition lateBand k q : Prop := let y:=lin3e699_pin.measured k q in
 (320320*(1021*y)<=69000*2^pK k /\ 3*2^pK k<=14*(1021*y))%Z.
(* train A without its first marker, then the word gap w and the older rows *)
Definition shortTrain k (w:nat) (O:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e20_den.trainRunsN (dtsN (PK k-1)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O).
Definition lateSite n q rear dst :=
 let ka:=level n in let h:=S (18+4*q) in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 exists s m,carryData ka (20+8*q+8) (S (S (3+2*q))) s m /\
 tailLate n (Lres (S n) (Fb1R (S n))) h a (S d)
  (lateObj ka (tokJ ka (i+2) (S d+2)) (L6K ka) (6*lin3e0_fastphi.LpF (PK ka-1))%N
    (shortTrain ka (lowerGap ka j d (bigToken s m)) (trailRuns (previousGaps ka q) rear))) dst /\
 seriesL ka (S d) (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a (S d)).

Lemma train_first k w O : 3<=k ->
 lin3b2_rle.den (trainRuns (PK k) w O) 0inf=lin3e9_inv.trailR [(6*lin3e0_fastphi.LpF (PK k-1))%N] (lin3b2_rle.den (shortTrain k w O) 0inf).
Proof.
 intro K.
Local Transparent trainRuns.
unfold trainRuns,shortTrain.
Local Opaque trainRuns.
assert (E:exists x,PK k=S x) by (exists (PK k-1);unfold PK;lia). destruct E as (x & E). rewrite E.
 replace (S x-1) with x by lia. reflexivity.
Qed.

Theorem tail_two_late n q rear c :
 let ka:=level n in 6<=ka ->
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 lateBand ka q -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ lateSite n q rear dst.
Proof.
 intros ka K7 Room Test (Bd1 & Bd2) (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 unfold lateSite. cbv zeta. fold ka.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by (clear - d;lia). apply V. lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);(clear - Ea a k ka;lia)) ltac:(clear - d;lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start. rewrite lin3f12_gap.six_gap in Start.
 unfold largeExp in E.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 assert (Y2:Yq ka (i+2) (S d+2)=(1021*lin3e699_pin.measured ka q)%Z).
 { rewrite Ej. replace (S d+2) with (S (2+d)) by lia. clear - A0 A4 B0 U a d j ka;lia. }
 assert (Mp:(0<lin3e699_pin.measured ka q)%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))). clear - A4 B0 Bd2 H U a d j ka;lia. }
 assert (Cp:(capK ka<=tokJ ka (i+2) (S d+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (i+2) (S d+1) ltac:(clear - d;lia) ltac:(rewrite Ej;unfold lin3e134_tok.expZ;(clear - A4 J a d j;lia)))).
   rewrite Ej. replace (S d+1) with (2+d) by lia. clear - A1 A4 B0 Bd1 Mp U a d j ka;lia. }
 destruct (finish_cross_late n l (S k) a (S d) _ (shortTrain ka w O) _ c K7 A4 ltac:(clear - d;lia) X ltac:(clear - Count k;lia) Ex Price Cp
   ltac:(fold ka i;rewrite Y2;exact (conj Bd1 Bd2)) eq_refl (train_first ka w O K) Start) as (dst & Run & End & Ser).
 exists dst. split;[exact Run|]. exists s,m. split;[exact C|exact (conj End Ser)].
Qed.
End lin3xe0_site.

Module lin3xe0_walk.
(* The register reading of the late object and of train A one marker shorter.
   Against the full / lean head: the late train has one more marker (3 df - 12), train A one fewer: the size after train A is the same. *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard lin3f10_body
 lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep lin3e111_marg
 lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition lateTrain k (t:Z) (Gx:N) : list N :=
 [Z.to_N (t-2);(6*LpF (PK k-1))%N;Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)]++dtsN (PK k-1).
Definition lateGap k (t:Z) (Gx:N) : N := Z.to_N (Z.of_N (6*LpF (PK k-1))-4*(4*((t-14)/3)+12-Z.of_N Gx)+12).

Lemma late_den k t Gx R2 : 3<=k -> (14<t)%Z -> (14<=3*(4*((t-14)/3)+12-Z.of_N Gx))%Z ->
 den (lateObj k t Gx (6*LpF (PK k-1))%N R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (lateTrain k t Gx)) (Dd *> [S0]^^(N.to_nat (lateGap k t Gx)) *> den R2 0inf).
Proof.
 intros K T D. unfold lateObj,lateGap. set (df:=(4*((t-14)/3)+12-Z.of_N Gx)%Z) in *.
 unfold lateRuns. rewrite trailRuns_den,trRuns_den,endRuns_den.
 rewrite markers.
 assert (G:lateGs (PK k-1) 0 (Z.to_N t) (N.of_nat (3+Z.to_nat (3*df-13)))=
   [Z.to_N (t-2);(6*LpF (PK k-1))%N;Z.to_N (3*df-12);(6*LpF (PK k-1-1))%N]).
 { unfold lateGs,lin3e24_law.frB. cbn [List.map List.seq rev app]. 
   assert (HL:forall x,N.of_nat (6*Lp x)=(6*LpF x)%N) by (intro x;rewrite LpF_eq,LpN_eq;lia).
   rewrite !HL. repeat f_equal;lia. }
 rewrite G. unfold lateTrain. fold df.
 assert (E:exists x,PK k-1=S (S x)) by (exists (2*P0K k-1);pose proof (proj1 (large_scale k K));unfold PK;lia).
 destruct E as (x & E). rewrite E. replace (S (S x)-1) with (S x) by lia.
 change (dtsN (S (S x))) with ((6*LpF (S x))%N::dtsN (S x)).
 rewrite dts_train by lia. reflexivity.
Qed.

Theorem late_read r k t Gx j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+PK k+2<=lin3e707_train.ceiling k ->
 broad k (Z.to_N (t-2)) ->
 broad k (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) -> rN (Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12))=2 ->
 snugR r k j h q 2 s ->
 exists d,vtrain s (lateTrain k t Gx)=Some d /\ snugR r k j h (q+PK k+2) 2 d.
Proof.
 intros R0 K J Q C B1 B3 Rs F. unfold lateTrain. set (e:=Z.to_N (3*(4*((t-14)/3)+12-Z.of_N Gx)-12)) in *.
 pose proof (proj1 (large_scale k K)) as Big.
 assert (B2:broad k (6*LpF (PK k-1))%N) by (apply inner_gap;unfold PK;lia).
 destruct (broad_train_r r k j h [Z.to_N (t-2);(6*LpF (PK k-1))%N] e R0 K J ltac:(constructor;[exact B1|constructor;[exact B2|constructor]]) B3
   q 2 s Q ltac:(cbn [length];unfold PK in *;lia) F) as (b & E & D).
 rewrite Rs in D. cbn [length] in D.
 destruct (units_read_r r k j h (PK k-1) R0 K J ltac:(lia) (q+2+1) b ltac:(lia) D) as (d & V & T).
 exists d. split.
 - change ([Z.to_N (t-2);(6*LpF (PK k-1))%N;e]++dtsN (PK k-1)) with (([Z.to_N (t-2);(6*LpF (PK k-1))%N]++[e])++dtsN (PK k-1)).
   rewrite vtrain_app,E. exact V.
 - replace (q+PK k+2) with (q+2+1+(PK k-1)) by (unfold PK;lia). exact T.
Qed.

Lemma lateL_bound k n t u os : seriesL k n t u os -> t<=n /\ 1<=u.
Proof. induction 1;lia. Qed.

Theorem series_walkL r k n t u os T R2 :
 rOK r -> 3<=k -> seriesL k n t u os -> (14<T)%Z ->
 (14<=3*(4*((T-14)/3)+12-Z.of_N (L6K k)))%Z ->
 broad k (Z.to_N (T-2)) ->
 broad k (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12)) -> rN (Z.to_N (3*(4*((T-14)/3)+12-Z.of_N (L6K k))-12))=2 ->
 forall f q s,64<=q -> q+u*(PK k+3)+n+2<=lin3e707_train.ceiling k+t ->
 phase_r r k f q s ->
 let b:=lastSide f u in
 exists d w obj len,
  StepM s obj len d /\ phase_r r k b w d /\
  w+1+t=q+u*(PK k+3)+n /\
  den (runsL k os (lateObj k T (L6K k) (6*LpF (PK k-1))%N R2)) 0inf=
   obj (Dd *> [S0]^^(N.to_nat (lateGap k T (L6K k))) *> den R2 0inf).
Proof.
 intros R0 K H T14 D14 B1 B3 Rs. induction H as [N|t u os m o H IH M N D];intros f q s Q C F b.
 - rewrite Nat.mul_1_l in C |- *.
   assert (U:b=f) by (unfold b,lastSide;destruct f;reflexivity). rewrite U.
   assert (X:exists d,vtrain s (lateTrain k T (L6K k))=Some d /\ phase_r r k f (q+PK k+2) d).
   { destruct f;cbn [phase_r] in *;[apply (late_read r k T (L6K k) KE 1)|apply (late_read r k T (L6K k) K1 0)];try assumption;try discriminate;lia. }
   destruct X as (d & V & A).
   exists d,(q+PK k+2). do 2 eexists. split;[exact (trainM_ok _ _ _ V)|].
   split;[exact A|]. split;[lia|]. cbn [runsL]. exact (late_den k T (L6K k) R2 K T14 D14).
 - rewrite Nat.mul_succ_l in C |- *.
   destruct (lateL_bound _ _ _ _ _ H) as (Bd & U1).
   destruct (whole_read_r r k t m o f q s R0 K Q ltac:(lia) N D F) as (a & d & E & V & A).
   set (q1:=q+PK k+2+(t-m)) in *.
   destruct (IH (negb f) q1 d ltac:(unfold q1;lia) ltac:(unfold q1;lia) A)
     as (e & w & obj & len & L & Uu & I & Eq).
   unfold b. rewrite nextSide.
   pose proof (StepM_trans _ _ _ _ _ _ _ (wordM_law _ _ _ _ E)
    (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ V) L)) as P.
   exists e,w. do 2 eexists. split;[exact P|].
   split;[exact Uu|]. split;[unfold q1 in I;lia|].
   rewrite (render_word _ _ _ _ _ _ _ K D),Eq,markers. reflexivity.
Qed.

(* the dead train of p markers behind a KV state / a KE state: any p between P0K + 1 and PK *)
Theorem short_v r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> P0K k<p<=PK k -> q+PK k+1<=lin3e707_train.ceiling k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+(p-1))) ->
 (BQ (q+(p-1))<=Z.of_N g<=64*Y)%Z -> snugR r k KV h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV h (q+p+2) (rN g) d.
Proof.
 intros R0 R1 K Q P C Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 destruct p as [|x];[lia|].
 pose proof (small_cost (P0K k) q ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as Sc.
 pose proof (inner_gap k x ltac:(lia)) as (G1 & G2).
 replace (S x-1) with x in * by lia.
 cbn [vobj]. cbn [dtsN vtrain].
 destruct (rejoin_two r (p4 (PK k)) h q s _ ltac:(unfold rOK in R0;(clear - R0;lia)) ltac:(clear - A B;lia) ltac:(clear - B Sc;lia) ltac:(clear - Q;lia)
   F ltac:(exact (Z.le_trans _ _ _ Sc G1)) ltac:(clear - A B G2;lia)) as (a & E & Fa).
 rewrite E.
 assert (R2:rN (6*LpF x)=2) by apply lin3e111_int.six_res.
 rewrite R2 in Fa.
 destruct (units_any r k KE h q 2 a x R0 K ltac:(discriminate) ltac:(lia) Q ltac:(left;reflexivity) Fa)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+S x+2) with (3+(q+x)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+x);try assumption;try discriminate;try lia;reflexivity.
Qed.
Theorem short_e r k h p q g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> 1<=p<=PK k ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+p)) ->
 (BQ (q+p)<=Z.of_N g<=64*Y)%Z -> snugR r k KE h q 2 s ->
 exists d,vobj s (lin3e51_sweepv.OA (dtsN p) g)=Some d /\
 margin (r+1) Y KV h (q+p+3) (rN g) d.
Proof.
 intros R0 R1 K Q P Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P1 & A & B).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 cbn [vobj].
 destruct (units_any r k KE h q 2 s p R0 K ltac:(discriminate) P Q ltac:(left;reflexivity) F)
   as (c & Ec & Gc).
 rewrite Ec.
 pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf Gc) as G3.
 replace (q+p+3) with (3+(q+p)) by lia.
 apply (end_r (r+1)%Z) with (k:=KE) (h:=h) (q:=q+p);try assumption;try discriminate;try lia;reflexivity.
Qed.
End lin3xe0_walk.

Module lin3xe0_read.
(* From the tail of a late CrossTwo stop to the front FE, size as in lin3v14_cross.qeCrossF (fold, metered) *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e227_relay lin3e134_tok lin3e137_cnt lin3e223_token lin3e223_cycle lin3e221_blocks lin3e368_origin
 lin3e83_law lin3e35_kap lin3e224_class lin3e91_chain lin3f01_enter lin3e699_pin lin3e707_token lin3e699_guard lin3e20_zone lin3e223_place
 lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3f02_child lin3i03_meter
 lin3i03_front lin3i08_root lin3i03_fold lin3i03_lead lin3h05_origin lin3h94_tail lin3h94_fold lin3e36_res lin3e108_l1s lin3e96_ind lin3e331_unit
 lin3e707_train lin3e707_cost lin3f10_guard lin3f10_stage lin3e709_walk lin3h96_walk lin3e93_sweep lin3e37_lean lin3e17_val lin3f14_child
 lin3e707_start lin3e111_marg lin3e216_room lin3e105_skel lin3e714_reserve lin3e0_fastphi lin3b1_jump lin3xe0_step lin3xe0_trail lin3xe0_site
 lin3xe0_walk.
Local Opaque trailIndex lin3f01_trail.headFits measured previousGaps.
Theorem met_final_late n Fb h a (objs:list obL) R c :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 firstIndex false h=i0K k+a -> 2*h+4<=cntA m false ->
 TrL k (a+2*turnsLeft m h) (tailSeed m+1) (L6K k) objs R (lin3e451_pairs.residual k (a+2*turnsLeft m h) (leftCount m) (Lres m Fb)) c ->
 exists dst,c -[tm]->+ dst /\ lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) (runsL k objs R) dst.
Proof.
 intros m k E One I N Start.
 pose proof (terminal_indexO false n h a I N One) as Z.
 pose proof (final_expO false m E One) as Exp. cbv zeta in Exp.
 fold m in Z. change (turnsLeftO false m h) with (turnsLeft m h) in Z. fold k m in Start. rewrite Z,One in Start.
 unfold lin3e451_pairs.residual in Start. cbn [seq map] in Start.
 rewrite (proj1 (lin3e79_pop.chk_shift k (nnL m) ltac:(unfold k,level;lia))) in Start.
 pose proof (lin3e330_five.retain_single m Fb (tailSeed m+1) (L6K k) (runsL k objs R) c E ltac:(lia) Start) as H.
 exact (lin3e760_fold.met_singleton_fold m Fb (tailSeed m+1) _ _ _ E Exp H).
Qed.
Theorem met_front_late n Fb Rr src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCount m=1 ->
 lin3e760_fold.metFold m Fb (tailSeed m+1) (L6K k) Rr src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb Rr dst.
Proof.
 intros m k E L F.
 unfold tailSeed in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lin3h94_lead.lead_passO false m Fb E L) as (d & P & D).
 destruct (trainM_ok _ _ _ P) as [H Cost].
 destruct (H _ _ A (Lpin m) u0 (den Rr 0inf)) as (W' & G' & u & V & Y & Eq).
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|].
 exists d,W',G',u. split;[exact (conj P D)|]. split;[exact V|]. split;[reflexivity|].
 exact (lin3e758_meter.meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ _ A))) Eq).
Qed.

Lemma short_den k w O : den (shortTrain k w O) 0inf=lin3e51_sweepv.objsV [lin3e51_sweepv.OA (dtsN (PK k-1)) (N.of_nat w)] (den O 0inf).
Proof. unfold shortTrain. rewrite lin3e20_den.trainRunsN_den. reflexivity. Qed.

Theorem late_trailS n Fb nt u os T w O :
 let k:=level n in let m:=S n in
 6<=k -> Nat.even m=true -> leftCount m=1 ->
 seriesL k nt (tailSeed m+1) u os -> 4<=u<=P0K k -> nt<=P0K k ->
 (2*p4 (upperP k)<=Z.of_nat w<=64*p4 (upperP k))%Z ->
 (let d:=(T-14)/3 in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN (PK k-1))-4*df+12 in
  3*d=T-14 /\ (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
  6*p4 (PK k)<T /\ (3*df-12) mod 4=2)%Z ->
 forall d0,frontP m Fb d0 ->
 exists obj len e q,StepM d0 obj len e /\
  q=2*PK k+7+u*(PK k+3)+nt /\
  deadR 9 (p4 (upperP k)) false q (lin3e105_skel.rN (N.of_nat w)) e /\
  den (runsL k os (lateObj k T (L6K k) (6*lin3e0_fastphi.LpF (PK k-1))%N (shortTrain k w O))) 0inf=obj (den O 0inf).
Proof.
 intros k m K7 Ev Lc Ser (U4 & Ub) Tb (Wlo & Whi) Win d0 [P D0].
 change (S m+2) with k in D0.
 assert (K:3<=k) by lia.
 assert (Ts:tailSeed m=2) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in Ser. cbv zeta in Win. destruct Win as (D3 & (E1 & E2) & (G1 & G2) & Gm & T6 & Em).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (Sb:(Z.of_N (L6K k)=8*p4 (PK k)-2)%Z).
 { pose proof (lin3w24_room.six_value k) as Sx. rewrite (lin3xe0_num.p4PK k) by exact K7. (clear - Sx k; lia). }
 set (df:=(4*((T-14)/3)+12-Z.of_N (L6K k))%Z) in *.
 assert (R8:rOK 8) by (unfold rOK;(clear;lia)).
 assert (R9:rOK (8+1)) by (unfold rOK;lia).
 assert (C:PK k+7+u*(PK k+3)+nt+2<=lin3e707_train.ceiling k+(2+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - Big D3 H Tb U4 Ub k; nia). }
 pose proof (snug_r _ _ _ _ _ _ D0) as D1.
 assert (X1:broad k (Z.to_N (T-2))) by (unfold broad;rewrite Z2N.id by (clear - B1 D3 E1 E2 Sb df k;lia);(clear - B1 B2 D3 E1 E2 Sb df k;lia)).
 assert (X3:broad k (Z.to_N (3*df-12))) by (unfold broad;rewrite Z2N.id by (clear - B1 E1 df k;lia);(clear - E1 E2 df k;lia)).
 assert (Res:forall z,(0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2).
 { intros z Z0 Zm. unfold lin3e105_skel.rN. replace (Z.to_N z mod 4)%N with (Z.to_N (z mod 4)) by (rewrite Z2N.inj_mod by (clear - Z0;lia);reflexivity). rewrite Zm. reflexivity. }
 assert (Xr:rN (Z.to_N (3*df-12))=2) by (apply Res;(first [clear - B1 E1 Em Gm df k; lia | clear - B1 E1 df k; lia | clear - Em Gm df k; lia | lia])).
 destruct (series_walkL 8 k nt _ u os T (shortTrain k w O) R8 K Ser ltac:((clear - B1 D3 E1 E2 Sb df k; lia)) ltac:(fold df;(clear - B1 E1 Sb df k; lia)) X1 X3 Xr false (PK k+7) d0
   ltac:(unfold PK;(clear - Big k; lia)) C D1) as (d1 & w1 & obj & len & Step & Lv & I & Eq).
 set (b:=lastSide false u) in *.
 set (g:=(6*Z.of_N (LpN (PK k-1))-4*df+12)%Z) in *.
 assert (Eg:lateGap k T (L6K k)=Z.to_N g).
 { unfold lateGap. fold df. unfold g. f_equal. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z. lia. }
 rewrite Eg in Eq.
 assert (Gz:Z.of_N (Z.to_N g)=g) by (apply Z2N.id;(clear - B1 G1 Gm g k;lia)).
 assert (Gr:rN (Z.to_N g)=2) by (apply Res;(clear - B1 G1 Gm Gz df g k;lia)).
 assert (W1:w1=PK k+3+u*(PK k+3)+nt) by (clear - B1 G1 Gm Gz I df g k;lia). clear I.
 assert (C2:w1+2*PK k+8<=lin3e707_train.ceiling k).
 { rewrite W1. unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - Big Gm Gz H Tb U4 Ub g k; nia). }
 pose proof (small_cost (P0K k) w1 ltac:((clear - Big k; lia)) ltac:(unfold lin3e707_train.ceiling in C2;(clear - B1 C2 G1 Gz U4 g k; lia))) as Sc1.
 pose proof (small_cost (P0K k) (w1+2*PK k+7) ltac:(clear - Big k;lia) ltac:(unfold lin3e707_train.ceiling in C2;(clear - C2 k;lia))) as Sc2.
 assert (Bm:forall x,x<=w1+2*PK k+7 -> (BQ x<=p4 (P0K k))%Z).
 { intros x Hx. apply small_cost;[(clear - Big k;lia)|]. unfold lin3e707_train.ceiling in C2. lia. }
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. clear - B1 G1 Gz U4 g k;lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by (clear - B1 B2 G1 Gz Up g k;lia).
 assert (Mu:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (W2:5*PK k+15<=w1) by (clear - B1 G1 Gz Mu W1 g k;lia).
 assert (Fin:exists e1 e,vend d1 true (Z.to_N g)=Some e1 /\ vobj e1 (lin3e51_sweepv.OA (dtsN (PK k-1)) (N.of_nat w))=Some e /\
   margin 9 (p4 (upperP k)) KV 1 (w1+PK k+4) (rN (N.of_nat w)) e).
 { assert (PKb:PK k=2*P0K k+2) by reflexivity.
   destruct b;cbn [phase_r] in Lv.
   - destruct (end_r 8 (p4 (PK k)) KE 1 w1 d1 (Z.to_N g) KV 1 (3+w1) R8 ltac:((clear - B1 B2 G1 Gz g k; lia)) ltac:((clear - Big PKb U4 W1 k; lia)) ltac:(discriminate) Lv
       ltac:(rewrite Gz;pose proof (Bm w1 ltac:((clear - Big PKb U4 k; lia)));(clear - B1 G1 Gz H g k; lia)) ltac:(rewrite Gz;(clear - G2 g k; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (short_v 8 k 1 (PK k-1) (3+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:((clear - Big PKb U4 W1 k; lia)) ltac:((clear - Big PKb U4 k; lia)) ltac:((clear - Big C2 PKb k; lia)) Y64
       (lift_ok 8 (upperP k) (3+w1+(PK k-1-1)) R8 ltac:(unfold upperP,Pnx;(clear - Big PKb U4 W1 W2 k; lia)))
       ltac:(rewrite nat_N_Z;pose proof (Bm (3+w1+(PK k-1-1)) ltac:((clear - Big PKb U4 k; lia)));(clear - B2 H Up Whi Wlo Y64 k; lia)) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4) with (3+w1+(PK k-1)+2) by (clear - B1 Big G1 Gm Gz PKb U4 df g k;lia). exact M.
   - destruct (end_r 8 (p4 (PK k)) K1 0 w1 d1 (Z.to_N g) KE 1 (2+w1) R8 ltac:((clear - B1 B2 G1 Gz g k; lia)) ltac:((clear - Big PKb U4 W1 k; lia)) ltac:(discriminate) Lv
       ltac:(rewrite Gz;pose proof (Bm w1 ltac:((clear - Big PKb U4 k; lia)));(clear - B1 G1 Gz H g k; lia)) ltac:(rewrite Gz;(clear - G2 g k; lia)) ltac:(rewrite Gr;reflexivity)) as (e1 & V1 & M1).
     rewrite Gr in M1.
     destruct (short_e 8 k 1 (PK k-1) (2+w1) (N.of_nat w) (p4 (upperP k)) e1 R8 R9 K ltac:((clear - Big PKb U4 W1 k; lia)) ltac:((clear - Big PKb U4 k; lia)) Y64
       (lift_ok 8 (upperP k) (2+w1+(PK k-1)) R8 ltac:(unfold upperP,Pnx;(clear - Big PKb U4 W1 W2 k; lia)))
       ltac:(rewrite nat_N_Z;pose proof (Bm (2+w1+(PK k-1)) ltac:((clear - Big PKb U4 k; lia)));(clear - B2 H Up Whi Wlo Y64 k; lia)) M1) as (e & V & M).
     exists e1,e. split;[exact V1|]. split;[exact V|]. replace (w1+PK k+4) with (2+w1+(PK k-1)+3) by (clear - B1 Big G1 Gm Gz PKb U4 df g k;lia). exact M. }
 destruct Fin as (e1 & e & V1 & V & M).
 assert (V0:vobj d1 (lin3e51_sweepv.OA [] (Z.to_N g))=Some e1) by exact V1.
 pose proof (StepM_trans _ _ _ _ _ _ _ Step
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ V0) (fullM_motion _ _ _ _ V))) as Run.
 do 2 eexists. exists e,(w1+PK k+4).
 split;[exact Run|]. split;[rewrite W1;(clear - k;lia)|]. split;[exact M|].
 rewrite Eq,short_den. reflexivity.
Qed.

Theorem late_site_reading n q rear src :
 let m:=S n in let k:=level n in let d:=twoExtra (S (S (3+2*q))) in
 let j:=nextEight (20+8*q+8) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=3 -> 6<=k ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 gates k (20+8*q+8) (S (S (3+2*q))) -> enables k j d ->
 lateBand k q ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs ->
 2*PK k+8+u*(PK k+3)+S d+length gs<=limit (upperP k) ->
 gs<>[] ->
 lateSite n q rear src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=2*PK k+7+u*(PK k+3)+S d+length gs /\
  metAt (lin3e395_band.initial_width m (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k d j u gs K4 K7 Room Room2 Gt En (Bd1 & Bd2) U4 Tg Lim Ne (s & mm & CD & At & Ser).
 fold k in CD.
 destruct (lin3i16_three.three_left n K4) as (Ev & One). fold m in Ev,One.
 assert (K:3<=k) by lia.
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as (Wb & Wr).
 assert (Ej:firstIndex false (18+4*q)=j) by (unfold j,firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=d) by (unfold d,twoExtra;lia).
 rewrite Ej,Ed in At. rewrite Ed in Ser.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns gs rear) in *.
 destruct (turn_facts n q Room) as (_ & J & E & I0 & _). fold k in J,E,I0.
 destruct (index_facts k (18+4*q) 1 I0) as (_ & A4 & X & Ei & _).
 replace (18+4*q+1) with (S (18+4*q)) in A4,X,Ei by lia.
 set (h:=S (18+4*q)) in *. set (a:=trailIndex k h) in *. set (i:=i0K k+(a-2)) in *.
 assert (N0:2*h+4<=cntA m false) by (unfold h;lia).
 destruct (met_final_late n (Fb1R m) h a _ _ src Ev One X N0 At) as (c2 & R2 & F).
 destruct (met_front_late n (Fb1R m) _ c2 Ev One F) as (mid & R3 & Fr).
 clear At F.
 set (T:=tokJ k (i+2) (S d+2)) in *.
 assert (Ub:u<=P0K k).
 { pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs. destruct (turns_spec m h N0) as (_ & T0). fold h u in T0. lia. }
 assert (Db:S d<=P0K k).
 { pose proof (lin3h96_series.count_smallO false n) as Cs. fold m k in Cs. lia. }
 assert (Win:(let d:=(T-14)/3 in let df:=4*d+12-Z.of_N (L6K k) in let g:=6*Z.of_N (LpN (PK k-1))-4*df+12 in
  3*d=T-14 /\ (p4 (P0K k)<=3*df-12<=64*p4 (PK k)) /\ (p4 (P0K k)<=g<=64*p4 (PK k)) /\ g mod 4=2 /\
  6*p4 (PK k)<T /\ (3*df-12) mod 4=2)%Z).
 { unfold largeExp in E. rewrite J in E.
   assert (Eij:i=20+8*(q+2)) by (unfold i,firstIndex,origin in *;lia).
   assert (Y2:Yq k (i+2) (S d+2)=(1021*lin3e699_pin.measured k q)%Z).
   { assert (U:Yq k (20+8*(q+2)) (2+(3+2*(q+2)))=lin3e699_pin.measured k q) by exact (lin3e699_guard.meter_formula k (q+2)).
     rewrite Eij,<-Ed.
     pose proof (lin3e134_tok.Yq_i2 k K (20+8*(q+2)) (S (2+(3+2*(q+2)))) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
     pose proof (lin3e134_tok.Yq_j1 k K (20+8*(q+2)) (2+(3+2*(q+2))) ltac:(clear - A4 a;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 a;lia))) as B0.
     replace (S (3+2*(q+2))+2) with (S (2+(3+2*(q+2)))) by lia. lia. }
   pose proof (lin3xe0_num.late_window k K7 (i+2) (S d+2) ltac:(clear - d;lia) ltac:(rewrite Eij;unfold lin3e92_inv.expOK;(clear - A4 Ed a d;lia))
     ltac:(rewrite Y2;exact (conj Bd1 Bd2))) as W. cbv zeta in W. fold T in W. cbv zeta. tauto. }
 set (Qe:=fun e:sst=>deadR 9 (p4 (upperP k)) false (2*PK k+7+u*(PK k+3)+S d) 3 e).
 assert (St:forall s0,frontP m (Fb1R m) s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den (runsL k (lateObjs n h a (S d)) (lateObj k T (L6K k) (6*lin3e0_fastphi.LpF (PK k-1))%N (shortTrain k w O))) 0inf=ob (den O 0inf)).
 { intros s0 F0.
   destruct (late_trailS n (Fb1R m) (S d) u _ T w O K7 Ev One Ser (conj U4 Ub) Db Wb Win s0 F0) as (obj & len & e & qe & S1 & Eq & De & Dn).
   assert (Wr2:lin3e105_skel.rN (N.of_nat w)=3) by exact Wr. rewrite Eq,Wr2 in De. exists obj,len,e. exact (conj S1 (conj De Dn)). }
 destruct (met_step _ m (frontP m (Fb1R m)) Qe _ (den O) mid St Fr) as (c4 & R4 & Pa).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. clear - A4 Big a k;lia. }
 set (qq:=2*PK k+7+u*(PK k+3)+S d) in *.
 assert (Q64:64<=qq) by (unfold qq,PK;(clear - A4 Big Ed I0 J U4 a d k u;lia)).
 change (upperP k) with (upperP (S m+2)) in Tg,Lim.
 destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl)|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
 destruct (met_turn _ m qq g gs' rear c4 P0 Tg1 Q64 ltac:(clear - A4 Lim a d k m qq u;lia) Pa) as (d1 & R5 & Pa1).
 destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(clear - A4 Lim a d k m qq u;lia) Pa1) as (d2 & R6 & Pa2).
 exists d2,(qq+length gs').
 split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R2 R3) R4) (evstep_trans _ _ _ _ R5 R6))|].
 split;[(clear - qq;lia)|]. exact Pa2.
Qed.
End lin3xe0_read.

Module lin3xe0_pass.
(* The stop pass of a late CrossTwo stop (k = 3 mod 4), both rears. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e227_relay lin3e699_guard lin3e671_law lin3e223_place
 lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e504_hist lin3e91_chain lin3e700_space lin3e712_rest lin3e93_sweep.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma late_turns n z : let m:=S n in let k:=level n in let q:=lastTurn k in k=z+7 -> 4<=lin3e705_end.turnsLeft m (S (18+4*q)).
Proof.
 intros m k q Kz.
 assert (N:n=z+3) by (unfold k,level in Kz;lia).
 destruct (lin3v05_front.cnt_closed m) as [C1 _].
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
 pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
 replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
 assert (Em:m=z+4) by (unfold m;lia).
 destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
 - revert C1 D4 FZ Em. generalize (4^(5+z)) (lin3e137_cnt.cntA m false). clear. intros. lia.
 - clear. lia.
 - revert C1 D4 FZ Em T2. generalize (4^(5+z)) (lin3e137_cnt.cntA m false) (lin3e705_end.turnsLeft m (S (18+4*q))). clear. intros. lia.
Qed.
End lin3xe0_pass.

Module lin3xv3_lwin.
(* The late lean place, numbers, for every level.
   Y = Yq k i j is the amount behind a trail token t = tokJ k i j whose closing gap is 6 LpN PK.  With a = 2^pK k, X = 4^PK = 16 a^4:
   df = 4 (t-14)/3 + 12 - 6 LpN PK is the room deficit of the lean place at the top depth K = PK-1.
   lateEdge (two linear tests on Y against a) gives every number premise of lin3xd2_trunc.e33_late:
   the window at contact level K-1, the parity, and a big closing gap 6 LpN K - 4 df + 12. *)
(* The late window at any depth e0, numbers (counterpart of lin3xe0_num.late_window, which is e0 = 0 behind lateEdge).
   t = tokJ k i j, d = (t-14)/3, df = 4 d + 12 - 6 LpN PK.  The second token dies at marker L = PK-2-e0.
   lateWin is the window itself (no algebra in R): Kd L + Tthr L <= df <= UKg L, the closing gap behind it at least X0 = p4 P0K, the extra marker 3 df - 12 at least X0, and L above P0K (the dead train of L markers is read by the register). *)
Import Individual62 lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end
 lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit.
Local Open Scope Z_scope.
Definition dfOf k (t:Z) : Z := 4*((t-14)/3)+12-Z.of_N (L6K k).
Lemma LpN_le n m : (n<=m)%nat -> 3*Z.of_N (LpN n)+1<=3*Z.of_N (LpN m)+1.
Proof. intro H. rewrite <-!lin3e35_hcr.pow4_L. apply Z.pow_le_mono_r;lia. Qed.
(* the head token of a CrossFour stop: tokJ at (firstIndex (18+4q) + 6, d + 4), d = 3+2(q+2); its amount is 1021*256*1021*measured *)
Definition lateT (k:nat) : Z := let q:=lin3e699_guard.lastTurn k in lin3e83_law.tokJ k (lin3e368_origin.firstIndex false (18+4*q)+6) (S (S (3+2*(q+2)))+2).
End lin3xv3_lwin.

Module lin3xv3_lwalk.
(* The register reading of the late object at depth e0 (counterpart of lin3xe0_walk.late_read / series_walkL, e0 = 0 there).
   The late train has the e0+1 markers 6 LpN (PK-1) .. 6 LpN (L+1) between the token and the extra marker 3 df - 12, then the dead train of L+1 markers (L = PK-2-e0): the size after it does not depend on e0.
   Head digit 1 (pinch, fold, line). *)
Import lin3b2_rle lin3d28_dd lin3e17_val lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk
 lin3e707_token lin3e707_cost lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard lin3f10_body
 lin3f10_stage lin3f10_cycle lin3f13_dead lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep lin3e111_marg
 lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition midG (L e:nat) : list N := List.map (fun b => (b-2)%N) (rev (lin3e24_law.frB L e)).
Lemma mid_in L e b : In b (midG L e) -> exists i,1<=i<=e /\ b=(6*LpF (L+i))%N.
Proof.
 unfold midG,lin3e24_law.frB. intro H. apply in_map_iff in H. destruct H as (x & <- & H). apply in_rev in H. apply in_map_iff in H.
 destruct H as (i & <- & H). apply in_seq in H. exists i. split;[lia|]. rewrite LpF_eq,LpN_eq. lia.
Qed.
End lin3xv3_lwalk.

Module lin3xw6_chain.
(* The m-step nested late window, numbers and the fall chain, the nesting depth a variable (the list es of fall lengths has m+1 entries).
   chainW k p L d es: a fresh climber of level L with deficit d in front of the train-A gaps 6 LpN (p-1), 6 LpN (p-2), ...
   step e::es': it falls e levels to L' = L-e (Kd L'+Tthr L' <= d <= UKg L', marker 3d-12 >= X0, L' > P0K), pays 4d-12 out of 6 LpN (p-1)
   and stands with deficit d' = 4d - 12 - 6 LpN (p-1) <= UKg L'; the last entry is followed by the closing gap -d' >= X0.
   chain_fall: the Fall chain of lin3xv8_fall; chain_facts: everything the reading needs (broad markers, residues, size length bs + Lf). headOK / fallOK: the interface for the trail, site, walk, read and stop files. *)
Import Individual62 lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e92_crossz lin3e92_inv lin3e707_token lin3e93_sweep lin3e108_end
 lin3d16_comp lin3d27_death lin3e24_coord lin3e9_unit lin3xv8_fall lin3e24_law lin3e17_val.
Local Open Scope Z_scope.
Local Notation LpF := lin3e0_fastphi.LpF.
Fixpoint chainW k (p L:nat) (d:Z) (es:list nat) : Prop :=
 match es with
 | [] => p4 (P0K k)<=-d
 | e::es' => let L':=(L-e)%nat in let d':=4*d-12-6*Z.of_N (LpN (p-1)) in
   (P0K k+2<=p)%nat /\ (e<=L)%nat /\ (P0K k<L')%nat /\ Kd L'+Tthr L'<=d<=UKg L' /\ d'<=UKg L' /\ p4 (P0K k)+12<=3*d /\ chainW k (p-1) L' d' es'
 end.
Fixpoint chainBs (p L:nat) (d:Z) (es:list nat) : list N :=
 match es with
 | [] => []
 | e::es' => chainBs (p-1) (L-e) (4*d-12-6*Z.of_N (LpN (p-1))) es'++Z.to_N (3*d-10)::frB (L-e) e
 end.
Fixpoint chainLf (L:nat) (es:list nat) : nat := match es with [] => L | e::es' => chainLf (L-e) es' end.
Fixpoint chainG (p:nat) (d:Z) (es:list nat) : N :=
 match es with [] => Z.to_N (-d) | _::es' => chainG (p-1) (4*d-12-6*Z.of_N (LpN (p-1))) es' end.
Fixpoint chainH (p:nat) (es:list nat) : list N := match es with [] => [] | _::es' => (6*LpF (p-1))%N::chainH (p-1) es' end.
Lemma LpN_odd n : exists v,Z.of_N (LpN (S n))=2*v+1.
Proof. exists (2*Z.of_N (LpN n)). rewrite lin3s7_blk.LpN_S. lia. Qed.
Lemma p4_pos n : 0<p4 n.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma next_mod p d : (2<=p)%nat -> d mod 4=2 -> (4*d-12-6*Z.of_N (LpN (p-1))) mod 4=2.
Proof.
 intros P D. destruct (LpN_odd (p-2)) as (v & Ev). replace (S (p-2)) with (p-1)%nat in Ev by lia.
 replace (4*d-12-6*Z.of_N (LpN (p-1))) with (2+(d-3*v-5)*4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma ev_of d : d mod 4=2 -> Z.even d=true.
Proof. intro D. apply Z.even_spec. exists (d/4*2+1). pose proof (Z.div_mod d 4 ltac:(lia)). lia. Qed.
Theorem chain_fall k es : forall p L d,(1<=L)%nat -> d mod 4=2 -> chainW k p L d es ->
 Fall L d (chainH p es) (chainBs p L d es) (chainLf L es) (chainG p d es) [].
Proof.
 induction es as [|e es IH];intros p L d L1 Dm W.
 - cbn [chainW chainH chainBs chainLf chainG] in W |- *. pose proof (p4_pos (P0K k)). apply F_stop;[exact L1|lia|lia].
 - cbn [chainW] in W. destruct W as (P2 & Le & Lp & (W1 & W2) & W3 & W4 & W5).
   cbn [chainH chainBs chainLf chainG].
   assert (He:Z.of_N (6*LpF (p-1))=6*Z.of_N (LpN (p-1))) by (rewrite N2Z.inj_mul,lin3e0_fastphi.LpF_eq;reflexivity).
   replace L with ((L-e)+e)%nat at 1 by lia.
   apply F_step;[lia|exact W1|right;exact W2|exact (ev_of d Dm)|rewrite He;exact W3|].
   rewrite He. apply IH;[lia|exact (next_mod p d ltac:(lia) Dm)|exact W5].
Qed.
Lemma chain_H k es : forall p L d,chainW k p L d es -> chainH p es=firstn (length es) (dtsN p).
Proof.
 induction es as [|e es IH];intros p L d W;[reflexivity|].
 cbn [chainW] in W. destruct W as (P2 & _ & _ & _ & _ & _ & W5).
 destruct p as [|p];[lia|]. cbn [chainH length firstn dtsN]. replace (S p-1)%nat with p in * by lia. f_equal. exact (IH p _ _ W5).
Qed.
Lemma chain_len k es : forall p L d,chainW k p L d es -> es<>[] -> (length es+P0K k+1<=p)%nat.
Proof.
 induction es as [|e es IH];intros p L d W N;[congruence|].
 cbn [chainW] in W. destruct W as (P2 & _ & _ & _ & _ & _ & W5). cbn [length].
 destruct es as [|e2 es2];[cbn;lia|]. pose proof (IH _ _ _ W5 ltac:(discriminate)). lia.
Qed.
Lemma res2 z : 0<=z -> z mod 4=2 -> lin3e105_skel.rN (Z.to_N z)=2%nat.
Proof.
 intros Z0 Zm. unfold lin3e105_skel.rN. replace (Z.to_N z mod 4)%N with (Z.to_N (z mod 4)) by (rewrite Z2N.inj_mod by lia;reflexivity). rewrite Zm. reflexivity.
Qed.
Lemma frB_len L e : length (frB L e)=e.
Proof. unfold frB. rewrite length_map,length_seq. reflexivity. Qed.
Section Facts.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Lemma lp_p4 n : (n<PK k)%nat -> 3*Z.of_N (LpN n)+1<=p4 (PK k).
Proof. intro H. rewrite <-lin3e35_hcr.pow4_L,p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Theorem chain_facts es : forall p L d,(L<PK k)%nat -> (p<=PK k)%nat -> d mod 4=2 -> -64*p4 (PK k)<=d -> chainW k p L d es ->
 Forall (fun b=>broad k (b-2)%N) (chainBs p L d es) /\
 (length (chainBs p L d es)+chainLf L es=L+length es)%nat /\ (chainLf L es<=L)%nat /\
 (es<>[] -> (P0K k<chainLf L es)%nat /\ exists b0 bs,chainBs p L d es=b0::bs /\ lin3e105_skel.rN (b0-2)%N=2%nat) /\
 (p4 (P0K k)<=Z.of_N (chainG p d es)<=64*p4 (PK k)) /\ lin3e105_skel.rN (chainG p d es)=2%nat.
Proof.
 induction es as [|e es IH];intros p L d LP PP Dm Dl W.
 - cbn [chainW chainBs chainLf chainG length] in W |- *. pose proof (p4_pos (P0K k)). split;[constructor|]. split;[lia|]. split;[lia|]. split;[intro C;congruence|].
   split;[rewrite Z2N.id by lia;lia|]. apply res2;[lia|]. replace (-d) with (2+(-(d/4)-1)*4) by (pose proof (Z.div_mod d 4 ltac:(lia));lia).
   rewrite Z.mod_add by lia. reflexivity.
 - cbn [chainW] in W. destruct W as (P2 & Le & Lp & (W1 & W2) & W3 & W4 & W5).
   set (L':=(L-e)%nat) in *. set (d':=4*d-12-6*Z.of_N (LpN (p-1))) in *.
   pose proof (lin3e707_token.large_scale k ltac:(lia)) as (Big & X0 & X1).
   assert (L1:(1<=L')%nat) by lia.
   pose proof (lin3e108_end.UKg_gen L' L1) as Ug. pose proof (lp_p4 L' ltac:(lia)) as Lq.
   pose proof (lp_p4 (p-1) ltac:(lia)) as Lq2.
   assert (Kp:0<=Z.of_N (lin3e9_inv.kap L')) by lia.
   assert (D':-64*p4 (PK k)<=d') by (unfold d';lia).
   destruct (IH (p-1)%nat L' d' ltac:(clear - Big L' LP P2 PP;lia) ltac:(clear - Big L' Lp P2 PP;lia) (next_mod p d ltac:(clear - Big P2;lia) Dm) D' W5) as (F & Ln & Lle & Ne & G & Gr).
   cbn [chainBs chainLf chainG]. fold L' d'.
   split;[|split;[|split;[|split;[|split]]]].
   + apply Forall_app. split;[exact F|]. constructor.
     * unfold broad. rewrite N2Z.inj_sub by lia. rewrite Z2N.id by lia. lia.
     * apply Forall_forall. intros b I.
       assert (I2:In ((b-2)%N) (lin3xv3_lwalk.midG L' e)) by (unfold lin3xv3_lwalk.midG;apply (in_map (fun b=>(b-2)%N));apply (proj1 (in_rev _ _));exact I).
       destruct (lin3xv3_lwalk.mid_in _ _ _ I2) as (x & Hx & Eb). rewrite Eb. apply lin3e709_body.inner_gap. lia.
   + rewrite length_app. cbn [length]. rewrite frB_len. lia.
   + clear - Big L' Lle Lp;lia.
   + intros _. destruct es as [|e2 es2].
     * cbn [chainBs chainLf] in *. split;[unfold L';lia|]. exists (Z.to_N (3*d-10)),(frB L' e). split;[reflexivity|].
       replace (Z.to_N (3*d-10)-2)%N with (Z.to_N (3*d-12)) by lia. apply res2;[lia|].
       replace (3*d-12) with (2+(3*(d/4)-2)*4) by (pose proof (Z.div_mod d 4 ltac:(clear;lia));(clear - Big Dm L' Lp;lia)). rewrite Z.mod_add by lia. reflexivity.
     * destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb). split;[exact Lp2|].
       exists b0,(bs++Z.to_N (3*d-10)::frB L' e). split;[rewrite Eb;reflexivity|exact Rb].
   + exact G.
   + exact Gr.
Qed.
End Facts.
(* the interface of the m-step head: the head token t, its deficit, any Fall chain against the gaps Hs; the reading facts with the size length bs + Lf + 1 = PK + m *)
Definition headOK k (t:Z) (Hs bs:list N) (Lf:nat) (g:N) : Prop :=
 let df:=4*((t-14)/3)+12-Z.of_N (L6K k) in 0<=df<=UKg (PK k-1) /\ Fall (PK k-1) df Hs bs Lf g [] /\ 6*p4 (PK k)<t.
Definition fallOK k (m:nat) (t:Z) (b0:N) (bs:list N) (Lf:nat) (g:N) : Prop :=
 headOK k t (firstn (S m) (dtsN (PK k))) (b0::bs) Lf g /\
 Forall (broad k) ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)) /\ broad k (b0-2)%N /\ lin3e105_skel.rN (b0-2)%N=2%nat /\
 (1<=Lf)%nat /\ (S Lf<=PK k)%nat /\ (length bs+Lf+1=PK k+m)%nat /\
 (p4 (P0K k)<=Z.of_N g<=64*p4 (PK k)) /\ lin3e105_skel.rN g=2%nat /\ (m<=P0K k)%nat.
(* the m-step window of the head token t = tokJ k i j: es = [e0; ...; em] (m = length of the tail), the first fall from PK-1 *)
Definition nestW k (e0:nat) (es:list nat) (t:Z) : Prop := chainW k (PK k) (PK k-1) (lin3xv3_lwin.dfOf k t) (e0::es).
Theorem nestW_fall k i j e0 es : (6<=k)%nat -> (2<=j)%nat -> expOK i j -> nestW k e0 es (tokJ k i j) ->
 exists b0 bs,chainBs (PK k) (PK k-1) (lin3xv3_lwin.dfOf k (tokJ k i j)) (e0::es)=b0::bs /\
  fallOK k (length es) (tokJ k i j) b0 bs (chainLf (PK k-1) (e0::es)) (chainG (PK k) (lin3xv3_lwin.dfOf k (tokJ k i j)) (e0::es)).
Proof.
 intros K7 J E W. set (t:=tokJ k i j) in *. set (df:=lin3xv3_lwin.dfOf k t) in *.
 pose proof (lin3e92_inv.tok_div3 k ltac:(lia) i j J E) as D3. pose proof (KR_UKg (PK k) ltac:(unfold PK;lia)) as Kr. fold t in D3.
 set (d:=(t-14)/3) in *.
 assert (D:3*d=t-14).
 { unfold d. replace (t-14) with ((UKg (PK k)-remT k i j)*3) by lia. rewrite Z.div_mul by lia. ring. }
 clear D3 Kr.
 pose proof (lin3e707_token.large_scale k ltac:(lia)) as (Big & X0 & X1).
 assert (P4b:3*Z.of_N (LpN (PK k))+1=4*p4 (PK k)).
 { rewrite <-lin3e35_hcr.pow4_L, p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 assert (L6:Z.of_N (L6K k)=6*Z.of_N (LpN (PK k))).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (lin3xe0_num.p4PK k K7) as Q. clear -Sx P4b Q. lia. }
 destruct (LpN_odd (PK k-1)) as (v & Ev). replace (S (PK k-1))%nat with (PK k) in Ev by (unfold PK;lia).
 assert (Dm:df mod 4=2).
 { unfold df,lin3xv3_lwin.dfOf. fold d. replace (4*d+12-Z.of_N (L6K k)) with (2+(d-3*v+1)*4) by lia. rewrite Z.mod_add by lia. reflexivity. }
 assert (W0:=W). unfold nestW in W0. cbn [chainW] in W0. fold df in W0.
 destruct W0 as (_ & Le & Lp & (W1 & W2) & _ & W4 & _).
 assert (Mo:UKg (PK k-1-e0)<=UKg (PK k-1)) by (replace (PK k-1)%nat with ((PK k-1-e0)+e0)%nat at 2 by lia;apply UKg_le;lia).
 pose proof (lin3e108_end.UKg_gen (PK k-1) ltac:(unfold PK;lia)) as Ug.
 pose proof (lp_p4 k K7 (PK k-1) ltac:(unfold PK;lia)) as Lq.
 assert (Kp:0<=Z.of_N (lin3e9_inv.kap (PK k-1))) by lia.
 assert (Df:df=4*d+12-Z.of_N (L6K k)) by reflexivity.
 destruct (chain_facts k K7 (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;(clear - Big;lia)) ltac:(clear;lia) Dm ltac:(clear - Big Dm Kp Lp Lq Mo Ug W2 W4 X0 df;lia) W) as (F & Ln & Lle & Ne & G & Gr).
 destruct (Ne ltac:(discriminate)) as (Lp2 & b0 & bs & Eb & Rb).
 pose proof (chain_fall k (e0::es) (PK k) (PK k-1) df ltac:(unfold PK;lia) Dm W) as Fl.
 rewrite (chain_H k (e0::es) (PK k) (PK k-1) df W) in Fl. rewrite Eb in Fl,F,Ln.
 pose proof (chain_len k (e0::es) (PK k) (PK k-1) df W ltac:(discriminate)) as Cl. cbn [length] in Cl.
 exists b0,bs. split;[exact Eb|]. split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
 - split;[unfold df in *;fold d;lia|]. split;[exact Fl|]. lia.
 - inversion F as [|x y Fb Fs]. subst.
   constructor;[unfold broad;rewrite Z2N.id by (clear - Big Cl D Df Kp L6 Lle Lp Lp2 Lq Mo P4b Ug W2 W4 X0 d df t;lia);(clear - Big Cl D Df Kp L6 Lle Lp Lp2 Lq Mo P4b Ug W2 W4 X0 d df t;lia)|].
   apply Forall_forall. intros x I. apply in_map_iff in I. destruct I as (y & <- & I). apply in_rev in I.
   exact (proj1 (Forall_forall _ _) Fs y I).
 - inversion F. assumption.
 - exact Rb.
 - lia.
 - lia.
 - cbn [length] in Ln. lia.
 - exact G.
 - exact Gr.
 - unfold PK in Cl. lia.
Qed.
(* The deterministic chain search: at each contact take the highest level L' = L-e (e = 0, 1, ...) whose window Kd L'+Tthr L' <= d <= UKg L' holds,
   pay, and stop when the new deficit is <= 0.  chainF = Some es gives the window (chainF_ok); chainF = None is a quantifier-free integer statement. *)
Fixpoint findE (k:nat) (d:Z) (L e n:nat) : option nat :=
 match n with
 | O => None
 | S n' => if andb (Kd (L-e)+Tthr (L-e) <=? d) (d <=? UKg (L-e)) then Some e else findE k d L (S e) n'
 end.
Fixpoint chainF (k f p L:nat) (d:Z) : option (list nat) :=
 match f with
 | O => None
 | S f' =>
   match findE k d L 0 (L-P0K k) with
   | None => None
   | Some e =>
     let L':=(L-e)%nat in let d':=4*d-12-6*Z.of_N (LpN (p-1)) in
     if andb (andb (Nat.leb (P0K k+2) p) (d'<=?UKg L')) (p4 (P0K k)+12<=?3*d) then
       (if d'<=?0 then (if p4 (P0K k)<=?-d' then Some [e] else None)
        else match chainF k f' (p-1) L' d' with Some es => Some (e::es) | None => None end)
     else None
   end
 end.
Lemma findE_ok k d L : forall n e r,findE k d L e n=Some r -> (e<=r)%nat /\ (r<e+n)%nat /\ Kd (L-r)+Tthr (L-r)<=d<=UKg (L-r).
Proof.
 induction n as [|n IH];intros e r F;cbn [findE] in F;[discriminate|].
 destruct (Kd (L-e)+Tthr (L-e) <=? d) eqn:A;destruct (d<=?UKg (L-e)) eqn:B;cbn [andb] in F.
 - injection F as <-. apply Z.leb_le in A,B. lia.
 - destruct (IH _ _ F). lia.
 - destruct (IH _ _ F). lia.
 - destruct (IH _ _ F). lia.
Qed.
Theorem chainF_ok k f : forall p L d es,chainF k f p L d=Some es -> chainW k p L d es.
Proof.
 induction f as [|f IH];intros p L d es F;cbn [chainF] in F;[discriminate|].
 destruct (findE k d L 0 (L-P0K k)) as [e|] eqn:Fe;[|discriminate].
 destruct (findE_ok k d L _ _ _ Fe) as (_ & Er & W1).
 destruct (Nat.leb (P0K k+2) p) eqn:P2;destruct (4*d-12-6*Z.of_N (LpN (p-1))<=?UKg (L-e)) eqn:W3;
  destruct (p4 (P0K k)+12<=?3*d) eqn:W4;cbn [andb] in F;try discriminate.
 apply Nat.leb_le in P2. apply Z.leb_le in W3,W4.
 destruct (4*d-12-6*Z.of_N (LpN (p-1))<=?0) eqn:D0.
 - destruct (p4 (P0K k)<=?-(4*d-12-6*Z.of_N (LpN (p-1)))) eqn:G;[|discriminate].
   injection F as <-. apply Z.leb_le in G. cbn [chainW]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact W1|]. split;[exact W3|]. split;[exact W4|exact G].
 - destruct (chainF k f (p-1) (L-e) (4*d-12-6*Z.of_N (LpN (p-1)))) as [es'|] eqn:R;[|discriminate].
   injection F as <-. cbn [chainW]. split;[lia|]. split;[lia|]. split;[lia|]. split;[exact W1|]. split;[exact W3|]. split;[exact W4|exact (IH _ _ _ _ R)].
Qed.
Lemma chainF_cons k f p L d es : chainF k f p L d=Some es -> exists e es',es=e::es'.
Proof.
 destruct f as [|f];cbn [chainF];[discriminate|]. destruct (findE k d L 0 (L-P0K k)) as [e|];[|discriminate].
 destruct (andb (andb _ _) _);[|discriminate]. destruct (_<=?0).
 - destruct (_<=?_);[|discriminate]. intro E. injection E as <-. eauto.
 - destruct (chainF k f _ _ _);[|discriminate]. intro E. injection E as <-. eauto.
Qed.
End lin3xw6_chain.

Module lin3xw6_trail.
(* The trail of a plan whose head is a nested late unit of any nesting depth, under lin3xw6_chain.headOK (any Fall chain against the gaps Hs, the head
   deficit in [0, UKg (PK-1)], t > 6 X). Train A loses its first length Hs markers (ER). *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt
 lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat
 lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step
 lin3v09_head lin3xv8_fstep lin3xe0_trail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem finish_cross_fallE Hs bs Lf g n l h a t R R2 c :
 let k:=level n in let i:=i0K k+(a-2) in
 6<=k -> 4<=a -> 1<=t -> firstIndex false h=i0K k+a -> 2*h+4<=cntA (S n) false ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xw6_chain.headOK k (tokJ k (i+2) (t+2)) Hs bs Lf g ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR Hs (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k false (cntA (S n) false) h l) c ->
 exists dst,c -[tm]->* dst /\ tailLate n l h a t (fallObjE k (tokJ k (i+2) (t+2)) bs Lf g [] R2) dst /\
  seriesL k t (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a t).
Proof.
 intros k i K7 A T X N E Y Cp Le ER Start.
 set (m:=S n) in *. set (u:=turnsLeft m h) in *.
 assert (K:3<=k) by lia.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 pose proof (fits_end m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeft m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (Ex2:expOK (i+2) (t+2)) by (unfold expOK in *;lia).
 destruct Le as (Dr & Fl & W6).
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffset m) (tailSeed m) v) in Eq,Ck. set (mm:=firstCount k (tailOffset m) (tailSeed m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffset m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by (clear - A H i k m;lia).
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists o,plan k (tailOffset m) v=(mm,o)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,o)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (o & Pl & S1).
 destruct (head_late k K i mm o _ t S1 J Exp Cp W6) as (Nm & M1 & Eo & Hh & Cap & Lo & Hi & Ok).
 replace (mm+3) with (t+2) in Lo,Hi by (clear - A Nm k mm;lia).
 pose proof (plan_length k (tailOffset m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCount m-2*h) with (2*S v+leftCount m) in Start by (clear - A L N k m;lia).
 rewrite (pair_suffix k l (S v) a (leftCount m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] R (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (G4:(4096<=L6K k)%N).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (proj1 (lin3xe0_num.a_big k K7)) as Ab.
   set (x:=(2^pK k)%Z) in *. clearbody x.
   assert (X1:(x<=x*x)%Z) by (apply Z.le_mul_diag_r;(clear - Ab;lia)).
   assert (X2:(x*x<=x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   assert (X3:(x*x*x<=x*x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   clear - Sx Ab X1 X2 X3. lia. }
 destruct (fall_stepE k _ K F a t mm (L6K k) R R2 _ _ _ _ _ _ c A ltac:((clear - A Len UU k m ms; lia)) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Lo) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Dr) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Fl) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by (clear - A Nm k mm;lia). replace (mm+1) with t in I1 by (clear - A Nm k mm;lia).
 replace (S (S a)) with (a+2) in I1 by (clear;lia).
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;(clear - A k; lia)).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:((clear - A; lia)) ltac:((clear - A Len k ms; lia)) ltac:(rewrite Ei;unfold expOK in *;(clear - Exp i; lia))
   ltac:(rewrite Ei;replace t with (mm+1) by (clear - A Nm k mm; lia);exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by (clear - A Nm k mm;lia).
 assert (Ser:seriesL k t (tailSeed m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffset m) (tailSeed m) v t B D ltac:(fold mm;(clear - Nm mm;lia))) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by lia.
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;(clear - Exp i;lia)) Cp ltac:(replace t with (mm+1) by (clear - A Nm k mm;lia);exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by (clear - A Len k ms;lia). exact Q. }
 split;[|unfold lateObjs;cbv zeta;fold m k i;replace (turnsLeft m h) with (S v) by (clear - A UU k m; lia);replace (S v-1) with v by (clear - A Len k ms; lia);rewrite Pl;exact Ser].
 unfold tailLate,lateObjs. cbv zeta. fold m k i.
 replace (turnsLeft m h) with (S v) by (clear - A UU k m;lia). replace (S v-1) with v by (clear - A Len k ms;lia). rewrite Pl. cbn [List.tl].
 pose proof (last_count k (tailOffset m) (tailSeed m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by (clear - A Nm k mm;lia). rewrite Ei,Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2*S v) in End by (clear - A Len k ms;lia). subst rest.
 replace (a+2*S (length ms)) with (a+2*S v) in End by (clear - A Len k ms;lia). exact End.
Qed.
End lin3xw6_trail.

Module lin3xw6b_land.
(* The deficit chain lands below 75/16, at every level.
   With a = 2^pK k, Y = c 2^v, u = uK k and the head deficit df given by 45 df = 24 X + 150 - D (X = 16 a^4, D = DT a Y u of lin3xw6b_core),
   under 60/13 < a/Y < 75/16, 4 <= v, 1 <= c and pK k + 4k + 27 <= 3v, the deterministic search lin3xw6_chain.chainF returns Some.
   dseq: the deficits of the chain; closed: 45 (dseq m) = 24 4^(PK-m) + 150 - 4^m D (by induction on the pay);
   window_low: Kd n + Tthr n = 2 LpN n + 4; descent: below a level whose window misses d, the empty sliver (lin3xw6b_core.sliver) puts d in a lower window;
   land: by induction on the fuel, every step has 4m + v + 3 <= pK, |dseq m| >= a^3, and the last deficit is <= -a^3 <= -X0. *)
Import Individual62 lin3k_phi lin3b1_jump lin3e35_kap lin3e37_lean lin3e83_law lin3e93_sweep lin3e108_end lin3d16_comp lin3d27_death lin3xw6_chain
 lin3xw6b_core.
Local Open Scope Z_scope.
Lemma window_low n : (1<=n)%nat -> Kd n+Tthr n=2*Z.of_N (LpN n)+4.
Proof.
 intro N. rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen n N).
 unfold Tthr,lin3d14_kappa.e. pose proof (lin3z07_low.SW_kapG n N) as S. lia.
Qed.
Lemma four_L n : 3*Z.of_N (LpN n)+1=4^(Z.of_nat n+1).
Proof. rewrite <-lin3e35_hcr.pow4_L. f_equal. lia. Qed.
Lemma ukg_up n : (1<=n)%nat -> UKg n<=8*Z.of_N (LpN n).
Proof. intro N. rewrite (lin3e108_end.UKg_gen n N). lia. Qed.
Lemma ukg_nonneg n : (1<=n)%nat -> 0<=UKg n.
Proof. intro N. pose proof (lin3e108_l1b.UKg_lo n N). pose proof (lin3e35_kap.LpN_lin n). lia. Qed.
Lemma findE_none k d L : forall n e,findE k d L e n=None -> forall x,(x<n)%nat -> ~(Kd (L-(e+x))+Tthr (L-(e+x))<=d<=UKg (L-(e+x))).
Proof.
 induction n as [|n IH];intros e F x X W;[lia|]. cbn [findE] in F.
 destruct (Kd (L-e)+Tthr (L-e) <=? d) eqn:A;destruct (d<=?UKg (L-e)) eqn:B;cbn [andb] in F;try discriminate.
 - destruct x as [|x];[apply Z.leb_nle in B;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
 - destruct x as [|x];[apply Z.leb_nle in A;replace (e+0)%nat with e in W by lia;lia|].
   apply (IH (S e) F x ltac:(clear - X;lia)). replace (S e+x)%nat with (e+S x)%nat by lia. exact W.
Qed.
Section Land.
Variable k : nat.
Hypothesis K7 : (6<=k)%nat.
Variables v c df : Z.
Notation P := (pK k).
Notation a := (2^pK k).
Notation u := (uK k).
Let Y := c*2^v.
Hypothesis V4 : 4<=v.
Hypothesis C1 : 1<=c.
Hypothesis Lo : 300*Y<65*a.
Hypothesis Hi : 16*a<75*Y.
Hypothesis V3 : P+4*Z.of_nat k+27<=3*v.
Let D := DT a Y u.
Hypothesis HD : 45*df=24*(16*(a*a*a*a))+150-D.
Lemma P_big : 579<=P.
Proof. pose proof (lin3v06_dates.pk_big k ltac:(lia)). lia. Qed.
Lemma v_le : v<=P.
Proof.
 pose proof P_big as Pb. destruct (Z.le_gt_cases v P) as [H|H];[exact H|exfalso].
 assert (2^P<2^v) by (apply Z.pow_lt_mono_r;lia). unfold Y in Lo.
 pose proof (mle 1 c (2^v) ltac:(apply Z.pow_nonneg;lia) C1). lia.
Qed.
Lemma u_le : 0<=u<=a.
Proof.
 unfold uK. split;[apply Z.pow_nonneg;lia|].
 change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3e92_crossz.pK_big k ltac:(lia)). lia.
Qed.
Lemma PKz : Z.of_nat (PK k)=2*P+2.
Proof. unfold PK,pK. lia. Qed.
Fixpoint dseq (m:nat) : Z := match m with O => df | S m' => 4*dseq m'-12-6*Z.of_N (LpN (PK k-m'-1)) end.
Theorem closed m : (m<PK k)%nat -> 45*dseq m=24*4^(Z.of_nat (PK k-m))+150-4^(Z.of_nat m)*D.
Proof.
 induction m as [|m IH];intro M.
 - cbn [dseq]. rewrite HD. replace (PK k-0)%nat with (PK k) by lia. rewrite <-p4_eq,(lin3xe0_num.p4PK k K7). change (4^Z.of_nat 0) with 1. ring.
 - cbn [dseq]. pose proof (IH ltac:(lia)) as H. pose proof (four_L (PK k-m-1)) as F.
   replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in F by lia.
   replace (Z.of_nat (PK k-m)) with (Z.of_nat (PK k-S m)+1) in F,H by lia.
   rewrite Z.pow_add_r in F,H by (clear - M V4;lia). rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. clear - D F H HD M V4;lia.
Qed.
Lemma QS m : (m<=PK k)%nat -> 4^(Z.of_nat m)*4^(Z.of_nat (PK k-m))=16*(a*a*a*a).
Proof.
 intro M. rewrite <-Z.pow_add_r by lia. replace (Z.of_nat m+Z.of_nat (PK k-m)) with (Z.of_nat (PK k)) by lia.
 rewrite <-p4_eq. exact (lin3xe0_num.p4PK k K7).
Qed.
Lemma Q2 m : 4^(Z.of_nat m)=2^(2*Z.of_nat m).
Proof. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. reflexivity. Qed.
Lemma step_facts m : (4*Z.of_nat m+v<=P+1) ->
 (0<dseq m -> 4*Z.of_nat m+v+3<=P) /\ (0<dseq m -> a*a*a<=dseq m) /\ (dseq m<=0 -> a*a*a<=-dseq m).
Proof.
 intro M. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 apply (core P v c u ltac:((clear - H; lia)) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) ltac:((clear; lia)) M (Q2 m) (QS m ltac:((clear - Mk; lia)))).
 exact (closed m Mk).
Qed.
Lemma pow2_lin x : 0<=x -> x<2^x.
Proof. intro H. apply Z.pow_gt_lin_r;lia. Qed.
Lemma sliver_at m n : 4*Z.of_nat m+v+3<=P -> (P0K k<n)%nat -> (n<=2*P0K k+1)%nat ->
 ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*dseq m<8*4^(Z.of_nat n+1)+10).
Proof.
 intros M N1 N2. pose proof P_big. pose proof v_le. pose proof u_le.
 assert (Mk:(m<PK k)%nat) by (pose proof PKz;lia).
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 apply (sliver P v c u ltac:(lia) V4 v_le C1 Lo Hi u_le (Z.of_nat m) (dseq m) (4^(Z.of_nat m)) (4^(Z.of_nat (PK k-m))) (Z.of_nat n) (4^(Z.of_nat n+1)) ltac:(lia) M (Q2 m) (closed m Mk)).
 - exists (2^(2*Z.of_nat (PK k-m)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by (pose proof PKz;(clear - H H0 H2 M Mk V4;lia)). f_equal. ring.
 - exists (2^(2*(Z.of_nat n+1)-v)). change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. f_equal. ring.
 - lia.
 - (* Q (3840 u + 876) + 450 P + 810 < 2^v *)
   assert (E1:4^(Z.of_nat m)*(3840*u+876)<=2^(2*Z.of_nat m+2*Z.of_nat k+13)).
   { rewrite Q2. unfold uK. change 4 with (2^2). rewrite <-Z.pow_mul_r by (clear - K7;lia).
     rewrite !Z.pow_add_r by lia. change (2^13) with 8192.
     assert (1<=2^(2*Z.of_nat k)) by (change 1 with (2^0);apply Z.pow_le_mono_r;lia).
     assert (0<2^(2*Z.of_nat m)) by (apply Z.pow_pos_nonneg;lia).
     pose proof (mle (3840*2^(2*Z.of_nat k)+876) (8192*2^(2*Z.of_nat k)) (2^(2*Z.of_nat m)) ltac:(clear - H3;lia) ltac:(clear - K7 V4;lia)). lia. }
   assert (E2:2^(2*Z.of_nat m+2*Z.of_nat k+13)<=2^(v-2)) by (apply Z.pow_le_mono_r;lia).
   assert (E3:450*P+810<=2^(v-2)).
   { pose proof (pow2_lin (v-13) ltac:(lia)) as L1. replace (v-2) with (11+(v-13)) by ring. rewrite Z.pow_add_r by (first [clear - H K7 V3 V4; lia | clear; lia | lia]). change (2^11) with 2048. lia. }
   assert (E4:2^v=2*2^(v-2)+2*2^(v-2)) by (replace v with (2+(v-2)) at 1 by ring;rewrite Z.pow_add_r by (first [clear - V4; lia | clear; lia | lia]);change (2^2) with 4;ring).
   assert (0<2^(v-2)) by (apply Z.pow_pos_nonneg;lia). clear - E1 E2 E3 E4 H V4;lia.
Qed.
(* below a window that misses d, the next window down holds d, or d is lower still *)
Lemma descent d L : (P0K k<L)%nat -> (L<=2*P0K k+1)%nat -> d<=UKg L -> 2*Z.of_N (LpN (S (P0K k)))+4<=d ->
 (forall n,(P0K k<n)%nat -> (n<=L)%nat -> ~(8*4^(Z.of_nat n+1)-15*Z.of_nat n-14<3*d<8*4^(Z.of_nat n+1)+10)) ->
 exists e,(e<L-P0K k)%nat /\ Kd (L-e)+Tthr (L-e)<=d<=UKg (L-e).
Proof.
 intros L1 L2 U Dlo SL.
 assert (C:forall e,(e<L-P0K k)%nat -> (exists x,(x<=e)%nat /\ Kd (L-x)+Tthr (L-x)<=d<=UKg (L-x)) \/ d<2*Z.of_N (LpN (L-e))+4).
 { induction e as [|e IH];intro E.
   - destruct (Z.le_gt_cases (2*Z.of_N (LpN L)+4) d) as [H|H].
     + left. exists 0%nat. split;[lia|]. replace (L-0)%nat with L by (clear - E V4;lia). rewrite (window_low L ltac:(lia)). lia.
     + right. replace (L-0)%nat with L by lia. exact H.
   - destruct (IH ltac:(clear - E;lia)) as [H|H];[left;destruct H as (x & X & W);exists x;split;[(clear - X;lia)|exact W]|].
     set (n:=(L-S e)%nat) in *.
     assert (En:(L-e)%nat=S n) by (unfold n;lia).
     rewrite En,lin3s7_blk.LpN_S in H.
     pose proof (SL n ltac:(unfold n;lia) ltac:(unfold n;lia)) as S0.
     pose proof (four_L n) as F.
     pose proof (lin3e108_l1b.UKg_lo n ltac:(unfold n;lia)) as Ul.
     assert (Hd:d<=8*Z.of_N (LpN n)-5*Z.of_nat n-2) by lia.
     destruct (Z.le_gt_cases (2*Z.of_N (LpN n)+4) d) as [H2|H2].
     + left. exists (S e). split;[lia|]. fold n. rewrite (window_low n ltac:(unfold n;(clear - E En F Hd L1 L2 V4 n;lia))). (clear - E En F H2 Hd L1 L2 S0 Ul V4 n; lia).
     + right. fold n. exact H2. }
 destruct (C (L-P0K k-1)%nat ltac:(lia)) as [(x & X & W)|H].
 - exists x. split;[lia|exact W].
 - exfalso. replace (L-(L-P0K k-1))%nat with (S (P0K k)) in H by lia. lia.
Qed.
Theorem land f : forall m L,4*Z.of_nat m+v+3<=P -> P<4*(Z.of_nat m+Z.of_nat f) -> (P0K k<L)%nat -> (L<=2*P0K k+1)%nat ->
 0<dseq m<=UKg L -> chainF k f (PK k-m) L (dseq m)<>None.
Proof.
 induction f as [|f IH];intros m L M Fm L1 L2 (D0 & DU).
 { exfalso. pose proof v_le. lia. }
 pose proof P_big as Pb. pose proof v_le as Vp.
 assert (Pz:P=Z.of_nat (P0K k)) by reflexivity.
 assert (PK2:(PK k=2*P0K k+2)%nat) by reflexivity.
 destruct (step_facts m ltac:(lia)) as (_ & Mag & _). pose proof (Mag D0) as Dm.
 set (d:=dseq m) in *.
 assert (A2:a*a=p4 (P0K k)) by (symmetry;exact (lin3xe0_num.p4P0 k K7)).
 assert (Ab:1048576<=a) by exact (proj1 (lin3xe0_num.a_big k K7)).
 assert (A3:1048576*(a*a)<=a*a*a) by (pose proof (mle 1048576 a (a*a) ltac:(apply Z.mul_nonneg_nonneg;lia) Ab);lia).
 pose proof (four_L (S (P0K k))) as F1.
 assert (F1':4^(Z.of_nat (S (P0K k))+1)=16*(a*a)).
 { replace (Z.of_nat (S (P0K k))+1) with (2+Z.of_nat (P0K k)) by lia. rewrite Z.pow_add_r by lia. rewrite <-p4_eq,<-A2. reflexivity. }
 assert (Dlo:2*Z.of_N (LpN (S (P0K k)))+4<=d) by lia.
 destruct (descent d L L1 L2 DU Dlo (fun n N1 N2 => sliver_at m n M N1 ltac:(lia))) as (e & Er & W).
 cbn [chainF].
 destruct (findE k d L 0 (L-P0K k)) as [r|] eqn:Fe.
 2:{ exfalso. apply (findE_none k d L _ 0 Fe e Er). replace (0+e)%nat with e by lia. exact W. }
 destruct (findE_ok k d L _ _ _ Fe) as (_ & Rr & (W1 & W2)).
 set (L':=(L-r)%nat) in *.
 set (d':=4*d-12-6*Z.of_N (LpN (PK k-m-1))).
 assert (Ed':d'=dseq (S m)) by reflexivity.
 destruct (step_facts (S m) ltac:(lia)) as (Pos' & Mag' & Neg').
 rewrite <-Ed' in Pos',Mag',Neg'.
 assert (Ul:0<=UKg L') by (apply ukg_nonneg;unfold L';lia).
 assert (Wb:d'<=UKg L').
 { destruct (Z.le_gt_cases d' 0) as [H|H];[lia|].
   (* d' > 0: L' >= PK-m-2, and d' < 24/45 4^(PK-m-1) + 4 *)
   pose proof (closed (S m) ltac:(lia)) as Cl. rewrite <-Ed' in Cl.
   assert (Dp:0<D) by (apply (D_pos P v c u);try (first [clear - C1 H Hi L1 Lo PK2 Pb Pos' Pz Rr V4 Vp Y d'; lia | clear - Pb; lia | clear - V4; lia | clear - Vp; lia | clear - C1; lia | clear - H L1 Lo PK2 Pb Pos' Pz Rr V4 Y d'; lia | clear - H Hi L1 PK2 Pb Pos' Pz Rr V4 Y d'; lia | clear; lia | lia]);exact u_le).
   assert (0<4^(Z.of_nat (S m))) by (apply Z.pow_pos_nonneg;(clear;lia)).
   assert (Qd:0<4^(Z.of_nat (S m))*D) by (apply Z.mul_pos_pos;(clear - D Dp H0;lia)).
   pose proof (ukg_up L' ltac:(unfold L';(clear - H L1 PK2 Pb Pos' Pz Rr V4 d';lia))) as Uu.
   pose proof (four_L L') as FL.
   pose proof (four_L (PK k-m-1)) as Fp. replace (Z.of_nat (PK k-m-1)+1) with (Z.of_nat (PK k-m)) in Fp by (clear - H L' L1 PK2 Pb Pos' Pz V4 d'; lia).
   assert (Lb:(PK k-m-2<=L')%nat).
   { destruct (Nat.le_gt_cases (PK k-m-2) L') as [X|X];[exact X|exfalso].
     assert (4^(Z.of_nat L'+1)*16<=4^(Z.of_nat (PK k-m))).
     { replace (Z.of_nat (PK k-m)) with ((Z.of_nat L'+1)+(Z.of_nat (PK k-m)-Z.of_nat L'-1)) by ring.
       rewrite (Z.pow_add_r 4 (Z.of_nat L'+1)) by (first [clear - H L' L1 PK2 Pb Pos' Pz V4 X d'; lia | clear - L'; lia | lia]). apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear;lia)|].
       change 16 with (4^2). apply Z.pow_le_mono_r;(first [clear - H L' L1 PK2 Pb Pos' Pz V4 X d'; lia | clear; lia | lia]). }
     unfold d' in H. (clear - Ab Cl D Dm FL Fp H H1 HD L' L1 Mag' Neg' Uu V4 W2 X d d'; lia). }
   pose proof (lin3e108_l1b.UKg_lo L' ltac:(unfold L';(clear - H L' L1 Lb PK2 Pb Pos' Pz V4 d'; lia))) as Ul2.
   assert (Lm:3*Z.of_N (LpN (PK k-m-2))+1<=3*Z.of_N (LpN L')+1) by (apply lin3xv3_lwin.LpN_le;exact Lb).
   pose proof (four_L (PK k-m-2)) as F2. replace (Z.of_nat (PK k-m-2)+1) with (Z.of_nat (PK k-S m)) in F2 by (clear - H L' L1 PK2 Pb Pos' Pz V4 d'; lia).
   assert (Big:1048576<=4^(Z.of_nat (PK k-S m))).
   { change 1048576 with (4^10). apply Z.pow_le_mono_r;(first [clear - H L' L1 Lb PK2 Pb Pos' Pz V4 d'; lia | clear; lia | lia]). }
   assert (Lsmall:5*Z.of_nat L'+2<=4^(Z.of_nat (PK k-S m))).
   { set (x:=Z.of_nat (PK k-S m)) in *. pose proof (pow2_lin x ltac:((clear - H L' L1 PK2 Pb Pos' Pz V4 d' x; lia))).
     assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (first [clear - H L' L1 PK2 Pb Pos' Pz V4 d' x; lia | clear; lia | lia]);f_equal;ring).
     assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;(first [clear - Cl D E4 H HD L' L1 Lb PK2 Pb Pos' Pz V4 d d' x; lia | clear; lia | lia])).
     pose proof (mle 1024 (2^x) (2^x) ltac:(clear - H2 x;lia) ltac:(clear - H2 x;lia)). (clear - Ab Cl D E4 F2 H H1 H2 H3 HD L' L1 L2 Mag' PK2 Pos' Pz Qd V4 d d' x; lia). }
   (clear - Ab Cl D Dm F2 HD L' L1 Lm Lsmall Qd Ul2 V4 W2 d d'; lia). }
 assert (Dle:p4 (P0K k)+12<=3*d) by (clear - A2 A3 Ab Dm F1 F1' L1 Mag' Neg' V4 d d';lia).
 assert (B1:Nat.leb (P0K k+2) (PK k-m)=true) by (apply Nat.leb_le;(clear - Ab L1 M Mag' Neg' PK2 Pb Pos' Pz V4 d';lia)).
 assert (B2:(d'<=?UKg L')=true) by (apply Z.leb_le;exact Wb).
 assert (B3:(p4 (P0K k)+12<=?3*d)=true) by (apply Z.leb_le;exact Dle).
 fold L'. fold d'. rewrite B1,B2,B3. cbn [andb].
 destruct (d'<=?0) eqn:Z0.
 - apply Z.leb_le in Z0. pose proof (Neg' Z0) as Ng.
   assert (B4:(p4 (P0K k)<=?-d')=true) by (apply Z.leb_le;lia). rewrite B4. discriminate.
 - apply Z.leb_nle in Z0.
   replace (PK k-m-1)%nat with (PK k-S m)%nat by (clear - L1 PK2 Pb Pos' Pz V4 Z0 d';lia).
   pose proof (Pos' ltac:(lia)) as M'.
   assert (IHc:chainF k f (PK k-S m) L' (dseq (S m))<>None).
   { apply IH;[(clear - M' Z0 d'; lia)|(clear - Fm Z0 d'; lia)|unfold L';(clear - L1 Pb Pz Rr V4 Z0 d'; lia)|unfold L';(clear - L1 L2 Pb Pz V4 Z0 d'; lia)|split;[(clear - Ab Ed' L1 Mag' V4 Z0 d d'; lia)|rewrite <-Ed';exact Wb]]. }
   rewrite <-Ed' in IHc. destruct (chainF k f (PK k-S m) L' d');[discriminate|congruence].
Qed.
Theorem land_top : chainF k (PK k) (PK k) (PK k-1) df<>None.
Proof.
 pose proof P_big as Pb. pose proof v_le as Vp. pose proof u_le as Uu.
 destruct (step_facts 0 ltac:(lia)) as (Pos & Mag & Neg).
 assert (D0:0<dseq 0).
 { destruct (Z.le_gt_cases (dseq 0) 0) as [H|H];[|exact H]. exfalso.
   (* the head deficit is positive: 45 df = 384 a^4 + 150 - D and 300 Y < 65 a *)
   pose proof (Neg H) as N0. cbn [dseq] in N0.
   pose proof (low_bounds P v c u ltac:(lia) V4 Vp C1 Lo Hi Uu) as (L0 & L1).
   fold Y in L0,L1. unfold D,DT in HD. set (lw:=lowT a Y u) in *.
   assert (Ab:1048576<=a) by exact (proj1 (lin3xe0_num.a_big k K7)).
   assert (E0:16<=65*a-300*Y).
   { pose proof (pow_split 2 v P ltac:(lia) Vp) as Ea.
     assert (Ee:65*a-300*Y=2^v*(65*2^(P-v)-300*c)) by (unfold Y;rewrite Ea at 1;ring).
     assert (16<=2^v) by (change 16 with (2^4);apply Z.pow_le_mono_r;lia).
     destruct (mul_ge_one (2^v) (65*2^(P-v)-300*c) ltac:(lia) ltac:(intro E;rewrite E in Ee;lia));lia. }
   assert (E1:16*(a*a*a)<=(65*a-300*Y)*(a*a*a)) by (apply mle;[apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia|lia]).
   assert (E2:45*dseq 0=384*(a*a*a)*(65*a-300*Y)+150-lw) by (cbn [dseq];rewrite HD;ring).
   lia. }
 pose proof (Pos D0) as M.
 replace (PK k) with (PK k-0)%nat at 2 by lia.
 apply land;[lia|unfold PK,pK;lia|unfold PK;lia|unfold PK;lia|].
 split;[exact D0|].
 (* df <= UKg (PK-1) *)
 pose proof (closed 0 ltac:(unfold PK;lia)) as Cl. replace (PK k-0)%nat with (PK k) in Cl by lia.
 assert (Dp:0<D) by (apply (D_pos P v c u);try (clear - C1 Hi Lo Pb Uu V4 Vp Y;lia);exact Uu).
 change (4^Z.of_nat 0) with 1 in Cl.
 pose proof (lin3e108_l1b.UKg_lo (PK k-1) ltac:(unfold PK;lia)) as Ul.
 pose proof (four_L (PK k-1)) as F. replace (Z.of_nat (PK k-1)+1) with (Z.of_nat (PK k)) in F by (unfold PK;lia).
 assert (Big:1048576<=4^(Z.of_nat (PK k))) by (change 1048576 with (4^10);apply Z.pow_le_mono_r;pose proof PKz;lia).
 assert (Ls:5*Z.of_nat (PK k-1)+2<=4^(Z.of_nat (PK k))).
 { set (x:=Z.of_nat (PK k)) in *. pose proof (pow2_lin x ltac:(lia)).
   assert (E4:4^x=2^x*2^x) by (change 4 with (2^2);rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - Pb V4 x;lia);f_equal;ring).
   assert (1024<=2^x) by (change 1024 with (2^10);apply Z.pow_le_mono_r;unfold x;pose proof PKz;lia).
   pose proof (mle 1024 (2^x) (2^x) ltac:(lia) ltac:(lia)). unfold x in *. lia. }
 lia.
Qed.
End Land.
End lin3xw6b_land.
