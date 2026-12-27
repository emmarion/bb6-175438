(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c2_to_c9_glue e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child e232_to_e493_land e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e272_to_h69_last e27_to_e38_up e30_to_e40_chk e343_to_e695_law e38_to_e579_speed
 e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e51_to_e111_item
 e570_to_e617_path e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e714_to_x04_gap e725_space_to_space
 e734_to_x03_tape e742_to_v05_band e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e84_to_e714_step e84_to_zq_form e93_to_e612_life
 ex6_to_h24_blank ex6u_to_i31_tower ex6u_to_xt1_lroot ex6u_to_xt1_lscan f14_to_v07_marg f14_to_v16_word f17_to_h93_rows h09_to_h50_depth
 h20_to_h30_restart h32_to_x21_row h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i04_to_v06_grow i12_to_w12_guards i42_to_xy3_slot
 v07_to_xb8_zeron v07_to_xs8_lad v08_to_xs8_ladmarg w58_to_xs8_ladfold x07_to_x29_debris x48_to_xw8b_two xw2_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3i43_size.
Import Znumtheory Zpow_facts lin3e35_kap lin3e20_zone lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K.
Lemma up_eq k : lin3e223_place.upperP k=8*P0K k+16.
Proof. unfold lin3e223_place.upperP,Pnx,PK. lia. Qed.
End lin3i43_size.

Module lin3x20_guard.
Import Znumtheory Zpow_facts lin3f10_guard lin3e41_tow lin3e39_inst lin3e38_lvl lin3x14_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Definition midF (fr:lin3f27_link.front) := match fr with F1 => F1 | _ => FE end.
Definition tieFront3 (q:nat) (fr:lin3f27_link.front) := match q,midF fr with
 | 0%nat,g => g | 1%nat,F1 => FE | 1%nat,_ => FV | 2%nat,F1 => FV | _,_ => F1 end.
Section Coord.
Variables (h q:nat).
Local Notation u := (thirdDate h+q)%nat.
Lemma gaps_mid fr : lin3i42_link.gapsG (fr,3%nat) (u/2)=(midF fr,3%nat) /\ lin3i42_link.gapsOKG (fr,3%nat) (u/2).
Proof.
 assert (H:(1<=u/2)%nat) by (apply lin3w01_ties.half_pos;unfold thirdDate;clear;lia). revert H. generalize (u/2)%nat. intros c H.
 destruct c as [|c];[exfalso;clear - H;lia|]. destruct fr;(split;[reflexivity|cbn;auto]).
Qed.
End Coord.
End lin3x20_guard.

Module lin3ex6u_y01h_free.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt lin3e39_inst.lamT Z.pow.
Fixpoint sizeZ (X:Z) (i:nat) : Z := match i with O => 4*(8*X+16)+8 | S j => 4*sizeZ X j+8 end.
Definition growB (u m P:Z) : Z := m+(m-u)*(P+3)+3*P+10.
Fixpoint growS (X:Z) (du dm:nat->Z) (i a:nat) : Z := match a with O => 0 | S a' => growB (du i) (dm i) (sizeZ X (S i))+growS X du dm (S i) a' end.
Local Open Scope nat_scope.
End lin3ex6u_y01h_free.

Module lin3x14_line.
Import lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop lin3e20_zone lin3e227_relay lin3e223_place lin3e368_origin lin3e35_kap lin3e137_cnt
 lin3e716_iter.
Local Open Scope nat_scope.
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Notation liftTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))))).
Lemma qe_lift n : qeLift n=2*P0K (level n)+14+liftTurns n*(2*P0K (level n)+5)+2*lastTurnL (level n).
Proof.
 unfold lin3x07_four.qeLift,lin3e227_relay.twoExtra,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1.
 match goal with |- context[lin3h94_tail.turnsLeftO true (S n) ?h] => generalize (lin3h94_tail.turnsLeftO true (S n) h) end.
 generalize (lastTurnL (level n)). intros q u. unfold PK. replace (2*P0K (level n)+2+3) with (2*P0K (level n)+5) by lia.
 generalize (u*(2*P0K (level n)+5)) (P0K (level n)). intros. lia.
Qed.
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> 4*zz<=p -> Z.to_nat (13+Z.of_nat zz-536870912)+(t+39+(2*(3+zz)+1))<=2*p+14+v*b+20.
Proof. intros A B C D. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Section Line.
Variables (n z CR:nat) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (liftTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation mm := (S (S QL)).
Local Notation qe := (qeLift n).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Definition sizesLift : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(mm-CR) /\ mm-CR<=P0K k /\ CR<mm /\ 10<=QL.
Hypothesis N : sizesLift.
Hypothesis G : rowsGrow ws+rowGrow d0 r0 CR mm<=8*T.
Lemma floor_lift : Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe.
Proof.
 destruct N as (H & _ & _ & _ & _ & _ & Q10).
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 assert (H4:4*z<=P0K k) by (pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _);cbv zeta in FZ;clear -FZ Fp;lia). rewrite qe_lift. pose proof (floor_arith _ _ _ _ _ _ L2 H Hz H4) as A. revert A Q10.
 generalize (u*(2*P0K k+5)) QL. intros. lia.
Qed.
Lemma low_lift : 2*T+(2*(3+z)+1)<=qe+(mm-CR)*(up+3).
Proof.
 destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_lift. pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H D) as A.
 assert (E:(mm-CR)*(up+3)+(mm-CR)=4*(mm-CR)*(2*P0K k+5)).
 { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A E Hz. generalize ((mm-CR)*(up+3)) (4*(mm-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (mm-CR). intros. lia.
Qed.
Lemma high_lift : qe+(rowsGrow ws+rowGrow d0 r0 CR mm)<=16*T /\ qe+(rowsGrow ws+rowGrow d0 r0 CR mm)+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(lia)) as B.
 rewrite qe_lift. revert Hx F1 Lu A B Q G Fp.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0 r0 CR mm). intros. split;lia.
Qed.
End Line.
End lin3x14_line.

Module lin3xf3_ofree.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h17_e546_gate lin3h22_values lin3h36_four lin3h51_adm lin3h40_route lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt lin3e39_inst.lamT Z.pow.
Definition growthO (X:Z) (M:nat) (CR QL m u2:Z) (du dm:nat->Z) : Prop :=
 growB CR (QL+1) (8*X+16)+(growB u2 (m+2) (sizeZ X 0)+growS X du dm 0 (S M))<=8*sizeZ X (S (S M)).
Local Open Scope nat_scope.
End lin3xf3_ofree.

Module lin3xw2_marg.
(* the register margin through the KE ladder of lin3xw2_fold, on every rung w and for both head digits x (1 pinch, fold, line; 0 child).
   Exit KV, digit x, q + 2p + 7 pairs, residue of the gap behind the older word: the same on every rung, and the same as with enough room. *)
Import Individual62 lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv
 lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen lin3v04_frozen lin3v07_zero lin3v07_marg
 lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold.
Local Open Scope nat_scope.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow.
Lemma nil_mg q Iv X0 m : 2<=q -> Mg (KE,[],q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N X0)%Z -> bres Iv=0 ->
 exists s',vfst (KE,[],q,Iv) X0=Some s' /\ (Mg s' (2*m-Z.of_N X0-40) /\ 2*zl s'=4*zl (KE,[],q,Iv))%Z.
Proof.
 intros Hq HM Hm Hh CO. destruct (lin3xb8_zeron.mf0n_bound q) as (V1 & V2). pose proof (p4_pos q) as PP.
 assert (EL:lval [] q Iv=Iv) by (unfold lval;rewrite CO;cbn [hv];lia).
 unfold vfst. rewrite CO,EL. cbn [andb Nat.eqb]. cbv zeta.
 assert (R0:(0<=Z.of_N X0)%Z) by lia. generalize dependent (Z.of_N X0). intros room Hh R0.
 generalize dependent (mf0Z (Z.of_nat q)). intros v V1 V2. generalize dependent (BQ q). intros bq Hm Hh V2.
 cbn [Mg] in HM. cbn [Mg zl].
 destruct HM as [HM|HM];lin3xb8_zeron.zt;cbn [andb] in *;try (exfalso;(first [clear - EL HM Hh Hm Hq PP T T0 T1 T2 T3 T4 V1 V2; lia | clear; lia | clear - Hh T2 V2; lia | clear - HM Hm Hq T1 T3 V1 V2; lia | clear - HM Hm Hq T0 V1 V2; lia | clear - Hq T; lia | clear - HM Hm Hq T3 V1 V2; lia | clear - HM Hm Hq T1 V1 V2; lia | clear - HM Hm T4 V1 V2; lia | clear - HM Hm T3 V1 V2; lia | clear - HM Hm T1 V1 V2; lia | clear - HM Hm T0 V1 V2; lia | clear - T0 T1 T4 V1; lia | clear - PP T0 T4; lia | clear - EL HM Hm Hq T4 V1 V2; lia | clear - HM Hm T3 T4 V1 V2; lia | clear - HM Hm T0 T1 T4 V1 V2; lia | clear - EL Hq T0 T1 T3 T4; lia | clear - HM Hm T0 T3 T4 V1 V2; lia | clear - EL Hq PP T0 T4; lia | clear - HM Hm T1 T3 T4 V1 V2; lia | lia]));(eexists;split;[reflexivity|]);cbn [Mg zl];(clear - HM R0; lia).
Qed.
Lemma bres_sub A X0 : (exists e,A=4*e)%Z -> bres (A-Z.of_N X0)=rN X0.
Proof.
 intros (e & ->). unfold bres,rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2Nat.id by (apply Z.mod_pos_bound;lia).
 change (Z.of_N 4) with 4%Z. replace (-(4*e-Z.of_N X0))%Z with (Z.of_N X0+(-e)*4)%Z by lia. apply Z.mod_add. lia.
Qed.
(* the first event for a first blank of residue 1 or 2 *)
Local Transparent vtrain.
Lemma train_nil a : vtrain a []=Some a.
Proof. reflexivity. Qed.
Lemma train_snoc X0 : forall hs s s',vtrain s hs=Some s' -> vtrain s (hs++[X0])=vmk s' X0.
Proof.
 induction hs as [|y t IH];intros s s' E;cbn [vtrain List.app] in *.
 - injection E as ->. destruct (vmk s' X0);reflexivity.
 - destruct (vmk s y);[exact (IH _ _ E)|discriminate].
Qed.
Local Opaque vtrain.
End lin3xw2_marg.

Module lin3xw8_marg.
(* The register margin through the KE ladder for any odd e.
   kw_res : the marker 3e + 20 has residue 3 e mod 4 (1 or 3); the rest R behind the refrozen word has residue 0, for both.
   first_kR, refrozen_kR, frzA_kR, tail_wordR : the steps of lin3xw2_marg with a first blank or marker of residue 3 allowed; the frozen word met at
   residue 3 is lin3w58_marg.vfrzN_mg.
   kw_word : for every rung w <= p and odd e: exit KV, digit x, q + 2p + 7 pairs. *)
Import Individual62 lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e107_skel lin3e82_word lin3e111_conv
 lin3e111_marg lin3e123_tg lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f14_frozen lin3v04_frozen lin3v07_zero lin3v07_marg
 lin3w58_frzn lin3w58_desc lin3w58_marg lin3xs8_ladcell lin3xs8_ladfold lin3xw2_tail lin3xw2_fold lin3xw2_marg lin3xw8_fold.
Local Open Scope nat_scope.
Local Opaque BQ p4 vmk vtrain vend vfrzN lin3xi3_cell.vlow.
Lemma kw_res p w g1 : kwB p w g1=true -> (rN (keX p w g1)=1 \/ rN (keX p w g1)=3) /\ rN (keR p w g1)=0.
Proof.
 intro H. destruct (kwB_ok p w g1 H) as ((_ & Hp) & (_ & _ & B3) & _). destruct (kwY_eq p w g1 H) as (PY & _).
 destruct (Lp_mod4 (p+1) ltac:(lia)) as (a & Ea). pose proof (LpN_eq (p+1)) as E1.
 assert (B4:(keE p w g1 mod 2=1)%N) by (apply N2Nat.inj;rewrite N2Nat.inj_mod;exact B3).
 unfold rN,keX,keR. generalize dependent (keE p w g1). intros e. intros.
 pose proof (N.div_mod e 2 ltac:(lia)) as D. rewrite B4 in D. set (d:=(e/2)%N) in *. clearbody d.
 pose proof (N.div_mod d 2 ltac:(lia)) as D2. pose proof (N.mod_lt d 2 ltac:(clear;lia)) as D3.
 set (d0:=(d mod 2)%N) in *. set (d1:=(d/2)%N) in *. clearbody d0 d1. subst e. subst d. split.
 - assert (Dd:d0=0%N \/ d0=1%N) by lia. destruct Dd as [->| ->];[right|left].
   + replace (3*(2*(2*d1+0)+1)+20)%N with (3+(3*d1+5)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
   + replace (3*(2*(2*d1+1)+1)+20)%N with (1+(3*d1+7)*4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
 - assert (EQ:exists k,(6*LpN (p+1)-8*LpN w-2*(2*(2*d1+d0)+1)-20=k*4)%N).
   { assert (Dd:d0=0%N \/ d0=1%N) by lia. destruct Dd as [->| ->];[exists (6*N.of_nat a-2*LpN w-2*d1-4)%N|exists (6*N.of_nat a-2*LpN w-2*d1-5)%N];(clear - E1 Ea; lia). }
   destruct EQ as (k & ->). rewrite N.Div0.mod_mul. reflexivity.
Qed.
Lemma first_kR r X x q s X0 : x<=1 ->
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N X0)%Z -> (Z.of_N X0+40<=32*X)%Z -> rN X0=1 \/ rN X0=2 \/ rN X0=3 -> margin r X KE x q 0 s ->
 exists a,vfst s X0=Some a /\ margin r X KE (1-x) (q+x) (rN X0) a.
Proof.
 intros Hx R0 A Q L U M4 F. destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & Len & -> & R).
 assert (B0:bres I=0) by (unfold bokP in R;lia).
 assert (Im:exists e,I=(4*e)%Z).
 { unfold bres in B0. exists (-((-I)/4))%Z. pose proof (Z.div_mod (-I) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (-I) 4 ltac:(lia)). lia. }
 assert (Pm:exists e,p4 q=(4*e)%Z) by (exists (p4 (q-1));rewrite <-p4S';f_equal;lia).

 destruct Hd as [|hd [|hd2 Hd]];cbn [length] in Len;[| |lia].
 - assert (X01:x=0) by lia. subst x.
   destruct (nil_mg q I X0 m ltac:(lia) M B L B0) as (a & E & HM & HT). exists a. split;[exact E|]. split.
   + destruct Im as (i & Im). destruct Pm as (e & Pm). clear - E Im Pm M4. unfold vfst in E.
     destruct (Nat.eqb (bres I) 0);[|discriminate]. cbv zeta in E. unfold fits,bokP.
     lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];(split;[reflexivity|]);(split;[reflexivity|]);(split;[lia|]);left;
      (split;[lia|]);apply bres_sub;exists (-2*i-1+4*e)%Z;lia.
   + eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
 - assert (X01:x=1) by lia. subst x.
   destruct (lin3xi3_marg.low_mg hd q I 0 X0 m ltac:(lia) M B L B0) as (a & E & HM & HT). exists a. split;[exact E|]. split.
   + destruct Im as (i & Im). destruct Pm as (e & Pm). clear - E Im Pm M4.
Local Transparent lin3xi3_cell.vlow.
unfold lin3xi3_cell.vlow in E.
Local Opaque lin3xi3_cell.vlow.
destruct (Nat.eqb (bres I) 0);[|discriminate]. unfold fits,bokP.
     lin3e105_skel.ifs E;apply Some_inj in E;subst a;cbn [length];(split;[reflexivity|]);(split;[reflexivity|]);(split;[lia|]);left;
      (split;[lia|]);apply bres_sub;exists (-2*i-1+8*e)%Z;lia.
   + eexists. split;[exact HM|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma refrozen_kR r X h q p s g c :
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z ->
 nchk p g=true -> c=1 \/ c=3 -> margin r X KE h q c s ->
 exists a,vfrzN s p g=Some a /\ margin r X KE (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R0 A Q L U G Cc F.
 destruct (bounds_r r _ _ _ _ _ _ R0 A Q F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & Len & -> & R).
 assert (B1:bres I=1 \/ bres I=3) by (unfold bokP in R;lia).
 destruct (vfrzN_mg Hd q I p g m ltac:(lia) M B L G ltac:(destruct B1 as [B1|B1];rewrite B1;reflexivity)) as (a & E & H & T).
 assert (HH:hok Hd=true).
 { destruct Hd as [|hd [|hd2 Hd]];cbn [Mg] in M;[reflexivity| |contradiction].
   cbn [hok]. apply Nat.leb_le. lia. }
 exists a. split;[exact E|]. split.
 - pose proof (vfrzN_sk Hd q I p g a ltac:(lia) E HH) as Fi. rewrite Len in Fi. exact Fi.
 - eexists. split;[exact H|]. unfold rOK,keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma frzA_kR r X h q p s g c : h<=1 -> 1<=p -> (c=0 \/ c=1 \/ c=3) ->
 rOK r -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*X)%Z -> (bnE p<=g)%N ->
 margin r X KE h q c s ->
 exists a,vfrzA s p g=Some a /\ margin r X KE (1-h) (q+h) (if Nat.eqb c 0 then 2 else 0) a.
Proof.
 intros H1 P1 C R0 A Q L U G F. pose proof F as (F1 & _). destruct s as [[[j Hd] v] I]. destruct F1 as (_ & Len & _ & RB).
 destruct C as [->|[->| ->]];cbn [Nat.eqb].
 - assert (B0:Nat.eqb (bres I) 0=true) by (apply Nat.eqb_eq;unfold bokP in RB;lia).
   destruct h as [|[|h]];[| |lia].
   + destruct (lin3xb8_zeron.zeroN_e r X q p _ g R0 A Q L U P1 G F) as (a & E & M). exists a.
     destruct Hd as [|hd Hd];[|discriminate Len]. unfold vfrzA. rewrite B0,Nat.add_0_r. exact (conj E M).
   + destruct (zero_e r X q p _ g R0 A Q L U P1 G F) as (a & E & M). exists a.
     destruct Hd as [|hd Hd];[discriminate Len|]. unfold vfrzA. rewrite B0,Nat.add_1_r. exact (conj E M).
 - assert (B0:Nat.eqb (bres I) 0=false) by (apply Nat.eqb_neq;unfold bokP in RB;lia).
   assert (NC:nchk p g=true) by (unfold nchk;apply andb_true_iff;split;[apply Nat.leb_le;lia|apply N.leb_le;exact G]).
   destruct (refrozen_kR r X h q p _ g 1 R0 A Q L U NC (or_introl eq_refl) F) as (a & E & M). exists a. unfold vfrzA. rewrite B0. split;[exact E|].
   destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
 - assert (B0:Nat.eqb (bres I) 0=false) by (apply Nat.eqb_neq;unfold bokP in RB;lia).
   assert (NC:nchk p g=true) by (unfold nchk;apply andb_true_iff;split;[apply Nat.leb_le;lia|apply N.leb_le;exact G]).
   destruct (refrozen_kR r X h q p _ g 3 R0 A Q L U NC (or_intror eq_refl) F) as (a & E & M). exists a. unfold vfrzA. rewrite B0. split;[exact E|].
   destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact M.
Qed.
(* the shared tail: from the register behind the first blank to the end of the older word *)
Theorem tail_wordR r P w h q c a ms X0 i R Pw g : (ms=[] /\ (c=0 \/ c=1 \/ c=3) /\ i=0) \/ (ms=hsL w (i-1)++[X0] /\ 1<=i /\ (c=1 \/ c=2) /\ (rN X0=1 \/ rN X0=3) /\ w+i<=P) ->
 h<=1 -> rOK r -> 128<=P -> 1<=w<=P -> 1<=Pw<=P -> 64<=q -> q+i+w+Pw+3<=limit P ->
 (Z.of_N X0<=64*p4 P)%Z -> (BQ (q+i)<=Z.of_N (6*LpN w))%Z -> (Z.of_N (6*LpN w)+40<=32*p4 P)%Z ->
 (BQ (q+i+h+w)<=Z.of_N R<=64*p4 P)%Z -> rN R=0 -> (BQ (q+i+h+w+2+Pw)<=Z.of_N g<=64*p4 P)%Z ->
 margin r (p4 P) KE h q c a ->
 exists t,vtl a ms w (bnE w+R) Pw g=Some t /\ margin r (p4 P) KV (1-h) (q+i+h+w+Pw+5) (rN g) t.
Proof.
 intros MS H1 R0 L W PW Q U SX B1 S2 B3 R4 B5 H. pose proof (big_price _ L) as X.
 assert (T:exists b c0,(c0=0 \/ c0=1 \/ c0=3) /\ vtrain a ms=Some b /\ margin r (p4 P) KE h (q+i) c0 b).
 { destruct MS as [(-> & C & ->)|(-> & I1 & C & RX & WI)].
   - exists a,c. rewrite Nat.add_0_r. split;[exact C|]. split;[apply train_nil|exact H].
   - destruct (lin3xs8_ladmarg.units_h r (p4 P) KE h w (i-1) q c a P R0 X eq_refl ltac:(lia) Q C eq_refl H) as (a1 & E1 & c1 & C1 & M1).
     destruct (marker_r r (p4 P) KE h (q+(i-1)) c1 a1 X0 R0 X ltac:(lia) ltac:(discriminate) M1 ltac:(destruct C1 as [->| ->];exact (N2Z.is_nonneg _)) SX) as (b & E2 & M2).
     exists b,(rN X0). split;[destruct RX as [-> | ->];[right;left|right;right];reflexivity|]. split.
     + rewrite (train_snoc _ _ _ _ E1). exact E2.
     + replace (q+i) with (S (q+(i-1))) by lia. exact M2. }
 destruct T as (b & c0 & C0 & Eb & Mb).
 destruct (frzA_kR r _ h (q+i) w b (bnE w+R)%N c0 H1 ltac:(lia) C0 R0 X ltac:(lia) B1 S2 ltac:(lia) Mb) as (e & Ee & He).
 assert (Un:exists d,vtrain e (dtsN w)=Some d /\ margin r (p4 P) KE (1-h) (q+i+h+w) 2 d).
 { destruct C0 as [->|[->| ->]];cbn [Nat.eqb] in He.
   - exact (units_two r P (1-h) (q+i+h) e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) He).
   - exact (units_from r P (1-h) (q+i+h) 0 e w R0 L ltac:(clear - W;lia) ltac:(clear - MS Q;lia) ltac:(clear - H1 PW U;lia) ltac:(left;reflexivity) He).
   - exact (units_from r P (1-h) (q+i+h) 0 e w R0 L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;reflexivity) He). }
 destruct Un as (d & Ed & Hd).
 destruct (end_false r _ (1-h) (q+i+h+w) d R R0 X ltac:(lia) B3 Hd) as (u & Eu & Hu). rewrite R4 in Hu.
 destruct (units_k r P (1-h) (q+i+h+w+2) u Pw R0 L ltac:(lia) ltac:(lia) ltac:(lia) Hu) as (v & Ev & Hv).
 destruct (end_false_k r _ (1-h) (q+i+h+w+2+Pw) v g R0 X ltac:(lia) B5 Hv) as (t & Et & Ht).
 exists t. split.
 - unfold vtl. rewrite Eb,Ee,Ed. replace (bnE w+R-bnE w)%N with R by (clear;lia). rewrite Eu,Ev. exact Et.
 - replace (q+i+h+w+Pw+5) with (q+i+h+w+2+Pw+3) by lia. exact Ht.
Qed.
Theorem kw_word r P p w x q s g1 g2 : x<=1 ->
 rOK r -> 128<=P -> p+1<=P -> 64<=q -> q+2*p+8<=limit P -> kwB p w g1=true -> (bnE (p+1)<=g2)%N ->
 (BQ q<=Z.of_N (keZ p w g1))%Z -> (BQ (q+x+(p-w))<=Z.of_N (6*LpN w))%Z -> (BQ (q+1+p)<=Z.of_N (keR p w g1))%Z ->
 (BQ (q+2*p+4)<=Z.of_N (g2-bnE (p+1))<=64*p4 P)%Z ->
 margin r (p4 P) KE x q 0 s ->
 exists a,vkw s p w g1 g2=Some a /\ margin r (p4 P) KV x (q+2*p+7) (rN (g2-bnE (p+1))) a.
Proof.
 intros Hx R0 L J Q U CB CG BZ Bx BR Bg H. pose proof (big_price _ L) as X.
 destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & _). destruct (kw_res p w g1 CB) as (RX & RR). destruct (kwY_eq p w g1 CB) as (PY & _).
 assert (SZ:(Z.of_N (keZ p w g1)+40<=32*p4 P /\ Z.of_N (keX p w g1)<=64*p4 P /\ Z.of_N (6*LpN w)+40<=32*p4 P /\ Z.of_N (keR p w g1)<=64*p4 P)%Z).
 { pose proof (lin3e216_room.compare_p4 (p+1) P J) as M.
   assert (E2:(p4 (p+1)=3*Z.of_nat (lin3k_phi.Lp p)+1)%Z) by (replace (p+1) with (S p) by (clear;lia);apply lin3e136_gap.p4_Lp).
   assert (L3:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   destruct (deep_L w (p-w)) as (l3 & Lw1 & Lw2). replace (w+(p-w)) with p in Lw1 by lia.
   pose proof (LpN_eq p). pose proof (LpN_eq (p+1)). pose proof (LpN_eq w). pose proof (lin3c2_phi.Lp_ge5 p ltac:(lia)).
   unfold keZ. destruct (Nat.eqb w p);unfold keX,keR in *;(first [clear - E2 H0 H1 L3 M PY; lia | clear - E2 H1 L3 M PY; lia | lia]). }
 destruct SZ as (S1 & S2 & S3 & S4).
 assert (RZ:rN (keZ p w g1)=if Nat.eqb w p then rN (keX p w g1) else 2).
 { unfold keZ. destruct (Nat.eqb w p);[reflexivity|]. unfold rN. pose proof (LpN_m4 p) as LM. rewrite N.Div0.mul_mod,LM. reflexivity. }
 destruct (first_kR r _ x q s (keZ p w g1) Hx R0 X ltac:(lia) BZ S1 ltac:(rewrite RZ;destruct (Nat.eqb w p);[destruct RX as [-> | ->];[left|right;right];reflexivity|right;left;reflexivity]) H) as (a & Ea & Ma).
 destruct (tail_wordR r P w (1-x) (q+x) (rN (keZ p w g1)) a (keM p w g1) (keX p w g1) (p-w) (keR p w g1) (p+1) (g2-bnE (p+1))%N) as (t & Et & Mt);
  try assumption;try lia.
 - unfold keM. rewrite RZ. destruct (Nat.eqb w p) eqn:E;[left;apply Nat.eqb_eq in E;split;[reflexivity|split;[destruct RX as [-> | ->];[right;left|right;right];reflexivity|lia]]|right;apply Nat.eqb_neq in E].
   replace (p-w-1) with (p-1-w) by (clear - E Hp Hw;lia). repeat split;try lia;exact RX.
 - replace (q+x+(p-w)+(1-x)+w) with (q+1+p) by lia. split;[exact BR|exact S4].
 - replace (q+x+(p-w)+(1-x)+w+2+(p+1)) with (q+2*p+4) by lia. exact Bg.
 - exists t. split.
   + unfold vkw. rewrite CB. apply N.leb_le in CG. rewrite CG. cbn [andb]. rewrite Ea. exact Et.
   + replace (1-(1-x)) with x in Mt by lia. replace (q+x+(p-w)+(1-x)+w+(p+1)+5) with (q+2*p+7) in Mt by lia. exact Mt.
Qed.
End lin3xw8_marg.
