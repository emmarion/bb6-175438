(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e221_partial e224_to_e483_uniform e22_to_e55_even e232_to_e493_land
 e234_to_h08_back e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e289_to_f80_f31_ten e292_to_e624_price e30_to_e40_chk
 e331_pack_to_pack e33_to_e115_p10 e343_to_e695_law e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge e426_to_f44_endv e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e51_to_e111_item e56_to_e57_ev e585_to_e684_depth e601_to_zh2_arm
 e648_to_x93_return e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e714_to_x04_gap e72_to_e76_stop
 e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e76_to_e121_irr e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form
 e93_to_e612_life e98_to_e130_ind ex6u_to_i31_tower f02_to_zq_fold f14_to_v16_word f17_to_h93_rows f78_to_f81_top i02_to_v14_face i03_to_zf0_contact
 i04_to_v06_grow i24_to_x05_three v19_to_w37_seed.
From L3 Require lin3e761_width.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v17_lsize.
Import lin3e41_tow lin3e221_loop lin3b2_rle lin3e20_zone lin3e223_place lin3e35_kap lin3e93_sweep.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation profile := lin3e584_row.profile.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma rowp_pl k J : lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J=lin3e38_lvl.PL k (2+J).
Proof. induction J as [|J IH];[reflexivity|]. replace (2+S J) with (S (2+J)) by lia. change (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) (S J)) with (Pnx (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J)). rewrite IH. reflexivity. Qed.
Lemma top_is_row k z : k=z+7 ->
 dP (profile k (S z))=lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP k)) (k-4).
Proof.
 intro K. rewrite lin3e684_depth.price_at.
 change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2). rewrite rowp_pl. f_equal. lia.
Qed.
Definition handWin n (v:nat) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in
 4*T+4*z+78<=4*v+2*P0K ka /\ 4*v+2*P0K ka<=8*T+4*z+2.
Local Transparent lin3e223_place.upperP.
Lemma virtual_index n z v :
 let ka:=level n in let T:=dP (profile ka (S z)) in let A1:=altitude ka (S z) in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> handWin n v ->
 dbAt ka z+19<=2+v+f-A1 /\ 2+v+f-A1+4<=A1 /\ A1<=2+v+f.
Proof.
 intros ka T A1 e C f K (H1 & H2). cbv zeta in H1,H2. fold ka in H1,H2.
 replace (ka-7) with z in H1,H2 by lia. fold T in H1,H2.
 pose proof (lin3v05_band.alt_closed ka z) as HA. fold T A1 in HA.
 pose proof (lin3v05_band.db_closed ka z) as HD. fold T in HD.
 pose proof (proj2 (lin3i25_sizes.level_far n (ka-4))) as HF. cbv zeta in HF. fold ka e C f in HF.
 pose proof (lin3i25_sizes.rowP_closed C (ka-4)) as HR.
 pose proof (top_is_row ka z K) as HT. fold T C in HT. rewrite <-HT in HR.
 pose proof (lin3i25_sizes.exit_gap n) as HE. fold ka e C in HE.
 assert (HC:C=32*P0K ka+72) by (unfold C,lin3e223_place.upperP,Pnx,PK;lia).
 assert (HJ:ka-4=z+3) by lia. rewrite HJ in HF,HR.
 revert H1 H2 HA HD HF HR HE HC.
 generalize (4^(z+3)*(3*C+8)),(dbAt ka z),(P0K ka). clearbody T A1 e C f. clear. intros W D0 p0. intros. lia.
Qed.
Theorem line_sizes n z v s p (R:list run) q' :
 let ka:=level n in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> 0<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 handWin n v -> 2*T<=q'<=16*T ->
 Cc+(2+v+f)<=p<=Cc+(2+v+f)+2 -> lin3e626_kind.suffix s p=den R 0inf ->
 (forall one,s<>lin3e626_kind.Swept one) ->
 64<=q' /\ Z.to_nat (13+Z.of_nat z-536870912)+(T+40)<=q'+5 /\ q'+5+3*T+12<=lin3e714_train.limit T /\
 lin3v11_loose.looseRoomG (13+Z.of_nat z+2) Cc (q'+5+3*T+9) /\
 match s with
 | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) (jxOf n) (S z) false (PEof Cc) (q'+5+3*T+9+Cc+3) p
 | _ => lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3)
 end.
Proof.
 intros ka T Cc e C f K Z1 Zc HW Q Pw Sf NS.
 destruct (lin3v14_face.top_any n z q' K Zc Q) as (A1 & A2 & A3 & A4).
 split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
 destruct (virtual_index n z v K HW) as (Lo & Hi & Ge). fold ka T e C f in Lo,Hi,Ge.
 set (u:=2+v+f-altitude ka (S z)) in *.
 assert (Pw2:u+altitude ka (S z)+Cc<=p<=u+altitude ka (S z)+Cc+4) by (unfold u;clear - Pw Ge;lia).
 destruct s as [one| | |].
 - exfalso. exact (NS one eq_refl).
 - exact (lin3v05_end.end_train n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_plain n z R q' u p K Z1 Q Lo Hi Pw2 Sf).
 - exact (lin3v05_end.end_ice n z q' u p K Z1 Q Lo Hi Pw2).
Qed.
Theorem cap_line n i (fb:N) : 3<=n -> Nat.even (S n)=true ->
 (lin3e395_band.initial_width (S n) fb<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Proof.
 intros H He.
 refine (Z.le_trans _ _ _ (lin3e761_width.odd_width (S n) _ He) _).
 rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 pose proof (lin3i18_cap.alt_low (lin3e221_loop.level (S n)) i) as A.
 pose proof (lin3i18_cap.limit_low (lin3e221_loop.level (S n)) i false) as L.
 pose proof (lin3e681_scale.scale_large (lin3e221_loop.level (S n)) ltac:(unfold lin3e221_loop.level;lia)) as G.
 replace (lin3e221_loop.level (S n)) with (S n+4) in * by (unfold lin3e221_loop.level;lia).
 revert S1 A L G. generalize (lin3e35_kap.P0K (S n+4)) (lin3e56_memo.lp (lin3e72_ind.seqL (S n)))
   (lin3e584_plan.altitude (S n+4) i) (lin3e769_width.upperLimit (S n+4) i false). intros. lia.
Qed.
End lin3v17_lsize.

Module lin3v19_floor.
Import lin3e41_tow lin3e221_loop lin3k_phi lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Lemma floor_arith (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 184*F<=6*c+3*(zz+4)+22 -> c<=2*ut+8*q+45 ->
 4*(F*p)+42*F+4*p+6<=ut*(2*p+5)+(q-C+1)*(8*p+19))%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 HF FL RH TH TL CN CU.
 assert (H1:(11973*p-24000*zz-4400000<=863784*ut)%Z) by lia.
 assert (H2:(1999000*p-148000000*zz-21500000000<=2662796136*(q-C))%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PZ:(376832*zz<=3*p)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RH TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(11973*(p*p)-24000*(zz*p)-4400000*p<=863784*(ut*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(1999000*(p*p)-148000000*(zz*p)-21500000000*p<=2662796136*(d*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(376832*(zz*p)<=3*(p*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PZ). lia. }
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { assert (X:((3*p+11)*p=368*F*p)%Z) by (rewrite HF;reflexivity). lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((d+1)*(8*p+19))%Z with (8*(d*p)+19*d+8*p+19)%Z by ring.
 clear H1 H2 PZ.
 revert M1 M2 M3 M4 M5 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Lemma lp_pow j : 3*lin3k_phi.Lp j+1=4^(S j).
Proof.
 induction j as [|j IH];[reflexivity|]. change (lin3k_phi.Lp (S j)) with (4*lin3k_phi.Lp j+1).
 rewrite (Nat.pow_succ_r' 4 (S j)). lia.
Qed.
Definition resOf n : nat :=
 lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)+3.
Lemma res_band n : lin3i25_band.irrBand (S n) (resOf n).
Proof. unfold lin3i25_band.irrBand,resOf. apply le_n. Qed.
Local Transparent lin3e223_place.upperP.
Lemma base_floor n z hh :
 let k:=level n in let q:=lastTurn k in let T:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 ->
 2*T+32*4^(5+z)+4*P0K k+12<=lin3v19_hbot.baseH n hh.
Proof.
 intros k q T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q in LS.
 destruct LS as (HF & FL & RH & _ & TH & TL & CN & _).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & HT3 & _). cbv zeta in HT3. fold T in HT3.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & _). fold k q in Cq.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:cntA (S n) false<=2*ut+8*q+45).
 { unfold ut,lin3e705_end.turnsLeft.
   assert (L2:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;destruct (Nat.even _);lia).
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   pose proof (Nat.mod_upper_bound (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2 ltac:(lia)) as MU.
   lia. }
 pose proof (floor_arith (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat (lin3e671_law.rootDate k)) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   HF FL RH TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:lin3e223_place.upperP k=8*P0K k+16) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT3 Cq. generalize (lin3e671_law.rootDate k),(4^(5+z)),(P0K k). clearbody ut q T. clear.
 intros C F p FA HT3 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia.
 lia.
Qed.
End lin3v19_floor.

Module lin3f29_class.
Import lin3e41_tow lin3b2_rle lin3e20_zone lin3e626_kind lin3e584_plan lin3e584_row lin3e628_ratio lin3f29_tail.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e137_cnt.cntA lin3e93_sweep.p4 lin3e111_marg.BQ.
Definition tailSet (t:bool) u r k z (kind:suffixKind) N :=
 let q:=S (Pnx (dP (profile k (S z)))) in
 exists s p rho,rho<4 /\ stableSize s p q /\
  (s=nextKind (Swept t) r /\ p=nextSize (Swept t) u (altitude k (S z)) r) /\
  kind=nextKind s rho /\ N=nextSize s p q rho.
Lemma tail_in_set t u r k z R : stableTail t u r k z R ->
 exists kind N,tailSet t u r k z kind N /\ lin3e626_kind.suffix kind N=den R 0inf.
Proof.
 intros (rho & L & St & E). do 2 eexists. split;[|exact E].
 do 2 eexists. exists rho. exact (conj L (conj St (conj (conj eq_refl eq_refl) (conj eq_refl eq_refl)))).
Qed.
End lin3f29_class.

Module lin3f30_class.
Import lin3e41_tow lin3e20_zone lin3e626_kind lin3e584_row lin3f29_class.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e137_cnt.cntA lin3e93_sweep.p4 lin3e111_marg.BQ
 lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma tail_bound t u r k z kind N :
 let q:=S (Pnx (dP (profile k (S z)))) in
 tailSet t u r k z kind N -> q+21<=N /\ N+3<=2*q.
Proof.
 intros q (s & p & rho & L & (S0 & A & B & _) & Dv & -> & ->). fold q.
 unfold nextKind,nextSize,lin3e366_train.sizeD,lin3e233_train.z3,
   lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent.
 destruct s as [one| | |];[contradiction| | |];destruct (Nat.even rho);cbn [negb];lia.
Qed.
End lin3f30_class.

Module lin3f30_ten.
Import lin3e20_zone lin3e105_skel lin3e93_sweep lin3f27_link.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX p4
 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Definition looseK (k:kd) := match k with KE=>KV | _=>KE end.
Definition looseH (k:kd) h := match k with K1=>flipH h | _=>h end.
Definition looseQ (k:kd) h q := match k with K1=>if Nat.eqb h 1 then 3+q else 2+q | _=>3+q end.
Lemma loose_end k h q b : k<>KV ->
 kend (k,h,q,2) true b=Some (looseK k,looseH k h,looseQ k h q,b).
Proof. destruct k;intro J;[reflexivity|reflexivity|congruence]. Qed.
Lemma loose_front fr q : fr<>FV -> looseQ (fK fr) (fH fr) q=3+q /\ looseH (fK fr) (fH fr)=0.
Proof. destruct fr;intro J;[split;reflexivity|split;reflexivity|congruence]. Qed.
Lemma trailRuns_cat a : forall b R,trailRuns (a++b) R=trailRuns a (trailRuns b R).
Proof. induction a as [|x a IH];intros b R;[reflexivity|]. cbn [app trailRuns]. rewrite IH. reflexivity. Qed.
End lin3f30_ten.

Module lin3f45_class.
Import lin3e626_kind lin3f27_link lin3f29_class lin3f30_ten lin3f44_endv.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX
 lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Definition farKindsD (t:bool) u r k z fr10 :=
 forall kind N,tailSet t u r k z kind N -> farOKd kind (looseK (fK fr10)).
Lemma next_not_swept s rho o : nextKind s rho<>Swept o.
Proof.
 destruct s as [one| | |];cbn [nextKind].
 - destruct (Nat.eqb rho (if one then 0 else 1));[discriminate|]. destruct one;discriminate.
 - discriminate.
 - destruct (Nat.even rho);discriminate.
 - destruct (Nat.even rho);discriminate.
Qed.
Theorem far_kinds_d t u r k z : farKindsD t u r k z F1.
Proof.
 intros kind N (s & p & rho & _ & _ & _ & E & _). cbn [fK looseK].
 pose proof (next_not_swept s rho) as NS. rewrite <-E in NS.
 destruct kind as [o| | |];cbn [farOKd];[exact (NS o eq_refl)|discriminate|reflexivity|reflexivity].
Qed.
End lin3f45_class.

Module lin3f80_f30_ten.
Import lin3f23_read lin3b2_rle lin3e17_val lin3e20_zone lin3f10_guard lin3e714_reserve lin3e105_skel lin3e93_sweep lin3f27_link lin3e739_pay
 lin3e525_tick lin3e718_object lin3e707_cost lin3e714_train lin3e714_step lin3f17_item lin3f30_ten.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX p4
 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Theorem loose_link mg C k h q s g :
 rOK mg -> 128<=C -> k<>KV -> looseBand C g -> Z.to_nat (mg-536870912)+(C+38)<=q -> q+C+1<=limit C ->
 margin mg (p4 C) k h q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (mg+1) (p4 (PEof C)) (looseK k) (looseH k h) (looseQ k h (q+C+1)) (rN g) e /\
  forall T,den (trailRuns [sixGap C] (runsA C (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J [G B] Q U H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3f17_item.paid_train mg k h R1 J C q s L ltac:(lia) U H) as (a & Tr & Va).
 unfold lin3f17_item.creditG in Va.
 pose proof (lin3e707_cost.small_cost C (q+C+1) L U) as S0.
 pose proof (big_price C L) as Y.
 pose proof (lift_any mg (p4 C) (PEof C) k h (q+C+1) 2 a R0 (p4_nonneg C) ltac:(unfold PEof;lia) Va) as E.
 destruct (lin3e714_step.bank_end (mg+1) (p4 (PEof C)) k h (q+C+1) a g _ _ _
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) J E ltac:(lia) ltac:(lia) (loose_end k h (q+C+1) (rN g) J))
   as (d & O & F).
 do 2 eexists. exists d.
 split;[apply (lin3f79_base.full_motionL s (sixGap C::dtsN C) g d);cbn [vobj];rewrite Tr;exact O|].
 split;[exact F|].
 intro T. rewrite (view_unit [sixGap C] C g T ltac:(lia)). reflexivity.
Qed.
End lin3f80_f30_ten.

Module lin3f80_f74_low.
Import lin3b2_rle lin3e227_upper lin3e525_tick lin3e0_fastphi lin3e331_unit lin3f10_guard lin3e714_reserve lin3e257_budget lin3e729_slots
 lin3e93_sweep lin3e20_zone lin3f30_ten lin3f27_fold lin3f40_pay lin3e572_start lin3e299_loose lin3f27_link lin3f31_ten lin3f74_low.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4
 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA
 Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow
 rowFront botMg lin3e653_find.limitAt.
Theorem ten_link2 mg D fr w lo hi fr10 bd yhi q s :
 tenGuard1 mg D fr w lo hi fr10 bd yhi -> lo<=q<=hi -> frontAt mg D fr q s ->
 exists obj len e mg' y,lin3f79_base.StepOKL s obj len e /\ rOK mg' /\
  margin mg' (p4 (PEof (Pnx D))) (looseK (fK fr10)) 0 y bd e /\
  q+tenLow D w+Pnx D+4<=y<=q+tenLen w+3*D+Pnx D+12 /\ y<=yhi /\
  forall T,den (runsZ D w T) 0inf=obj (den T 0inf).
Proof.
 intros (gs & G & oa & ob & u & -> & R0 & R3 & L & Lo & Rm & Lr & Hi1 & Hi2 & Yh & Tg & Bg & Fr & Nv & Band & Dg) Q H.
 assert (TLw:tenLow D ((gs++[G],oa,ob)::singleton (Pnx D) u)=botLow D (0,G,oa,ob)) by (destruct oa,ob;reflexivity).
 assert (TLn:tenLen ((gs++[G],oa,ob)::singleton (Pnx D) u)=S (length gs)) by (cbn [tenLen];apply last_length).
 rewrite TLw,TLn. clear TLw TLn.
 set (C:=Pnx D) in *. set (g:=Z.to_N (u-tollL C)) in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 assert (CD:C=4*D+8) by reflexivity.
 destruct (gaps_front mg D fr gs q s R1 L Tg ltac:(lia) ltac:(lia) H) as (e1 & E1 & M1).
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 pose proof (gapAdj_le fr (length gs)) as Adj.
 set (fr1:=afterGaps fr (length gs)) in *. set (q1:=q+length gs-gapAdj fr (length gs)) in *.
 set (v:=(0,G,oa,ob):lin3e257_budget.fields) in *.
 assert (Rm1:botRoom D v (q1-Z.to_nat (mg-536870912))) by (apply (botRoom_mono D v (lo+length gs-gapAdj fr (length gs)-Z.to_nat (mg-536870912)));[unfold q1;(clear - Adj Lo Q; lia)|exact Rm]).
 destruct (lin3f80_f31_ten.bottom_link1 mg D fr1 v q1 e1 R0 ltac:(unfold rOK in *;lia) L Bg Rm1 ltac:(unfold q1;lia) M1)
   as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & D2).
 rewrite Fr in M2. pose proof (botMg_bound v) as Bm.
 assert (R2:rOK (mg+botMg v)) by (unfold rOK in *;(clear - Bm C CD L Lr Q R1 W2 q1 v; lia)).
 assert (Jk:fK fr10<>KV) by (destruct fr10;try discriminate;congruence).
 destruct (lin3f80_f30_ten.loose_link (mg+botMg v) C (fK fr10) (fH fr10) q2 e2 g R2 ltac:((clear - C CD L Lr Q W2 q1 v; lia)) Jk Band
   ltac:(unfold q1 in W2;(clear - Bm C CD L Lr Q W2 v; lia)) ltac:(unfold q1 in W2;(clear - C CD Hi2 L Lr Q W2 v; lia)) M2) as (o3 & l3 & e3 & Run3 & M3 & D3).
 destruct (loose_front fr10 (q2+C+1) Nv) as [Eq Eh]. rewrite Eq,Eh,Dg in M3.
 do 3 eexists. exists (mg+botMg v+1)%Z,(3+(q2+C+1)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[unfold rOK in *;lia|]. split;[exact M3|]. split;[unfold q1 in W2;(clear - Adj C CD L Lr Q W2 v; lia)|]. split;[unfold q1 in W2;(clear - C CD L Lr Q W2 Yh v; lia)|].
 intro T. unfold singleton,loose. cbn [runsZ].
 change (runsB (Pnx D) None T) with T.
 rewrite trailRuns_cat,trailRuns_den,markers.
 change (trailRuns [G] (runsA D oa (runsB D ob ?X))) with (slotRuns D v X).
 rewrite D2. fold C. change (6*lin3e0_fastphi.LpF C)%N with (sixGap C). fold g.
 rewrite D3. reflexivity.
Qed.
End lin3f80_f74_low.

Module lin3f85_top.
Import lin3e17_val lin3e96_ind lin3e91_chain lin3e112_join lin3f10_guard lin3e714_reserve lin3e93_sweep lin3e112_cls.
Local Opaque lin3e27_geo.lam2 p4 lin3e111_marg.BQ lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Definition endStateM m (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) (res:nat) (dst:Q*tape) :=
 let u:=lin3e91_chain.Fb1R m in
 exists (G gd len:nat) (st:sst) r X kd hd y b,
  Z.of_nat gd=lin3e91_irr.gDeath (S (S m)) (lin3e72_ind.seqL (S m)) (lin3e96_ind.Fb0of m (lin3e112_join.aEBN m u)) (lin3e17_val.dtsN (S (lin3e112_cls.qE m))) /\
  dst=lin3e96_ind.DthAt (S m) (Z.to_N (lin3e91_irr.Fb1I (S (S m)) (lin3e72_ind.seqL (S m)) (lin3e96_ind.Fb0of m (lin3e112_join.aEBN m u)) (lin3e17_val.dtsN (S (lin3e112_cls.qE m))))) true gd
    (lin3e202_path.at_B m G (lin3f07_parent.endTail st)) /\
  lin3e25_body.Fin (lin3f07_parent.endTail st) /\ lin3e218_space.ample res G /\
  G=Z.to_nat (lin3f07_class.ggR m u len st-lin3e121_ind.costL m u) /\
  rOK r /\ (0<=X)%Z /\ lin3e714_reserve.margin r X kd hd y b st /\ Pr kd hd y len.
End lin3f85_top.

Module lin3i30_top.
Import lin3b2_rle lin3e93_sweep lin3e768_choose lin3f49_tail lin3f85_top.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e786_fields.rootBottom
 lin3e716_iter.rearAfter p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate
 lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL
 lin3e570_row.rowFund lin3e729_caller.returnFields lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma end_state_mono m (P P':lin3e93_sweep.kd->nat->nat->nat->Prop) res (dst:Q*tape) :
 (forall kd hd y len,P kd hd y len -> P' kd hd y len) -> endStateM m P res dst -> endStateM m P' res dst.
Proof.
 intros Mo (G & gd & len & st & r & X & kd & hd & y & b & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
 exists G,gd,len,st,r,X. exists kd,hd,y,b.
 exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (Mo _ _ _ _ A9))))))))).
Qed.
End lin3i30_top.

Module lin3h21_entry.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3b1_jump lin3e82_word lin3e93_sweep lin3e107_cfold lin3e112_cls lin3e112_join lin3e121_ind
 lin3e91_chain lin3f77_gap lin3e35_kap lin3e36_res ListNotations.
Local Open Scope Z_scope.
Definition hBound (ka:nat) : Z :=
 2^(4*Z.of_nat (P0K ka)+9)+3*2^(Z.of_nat (P0K ka)+3)+64*4^Z.of_nat ka+19.
Lemma hOf_upper ka nn : lin3e109_cst.hOf ka nn<=hBound ka.
Proof.
 unfold lin3e109_cst.hOf,hBound.
 pose proof (lin3e109_num.tokJ2_bounds ka (i0K ka+(nn-2)) ltac:(unfold i0K;lia)) as H. cbv zeta in H.
 destruct H as [_ H].
 pose proof (lin3e89_tokj.Bq_pos ka) as B.
 assert (Y:0<=1479*lin3e83_law.cqK ka*16^Z.of_nat (i0K ka+(nn-2))).
 { unfold lin3e83_law.cqK,lin3e83_law.uK.
   pose proof (Z.pow_nonneg 4 (Z.of_nat ka) ltac:(lia)).
   pose proof (Z.pow_nonneg 16 (Z.of_nat (i0K ka+(nn-2))) ltac:(lia)). nia. }
 unfold lin3e83_law.uK in H.
 set (Yy:=1479*lin3e83_law.cqK ka*16^Z.of_nat (i0K ka+(nn-2))) in *.
 set (b:=lin3e83_law.Bq ka) in *.
 set (a1:=2^(4*Z.of_nat (P0K ka)+9)) in *. set (a2:=2^(Z.of_nat (P0K ka)+3)) in *.
 set (a3:=4^Z.of_nat ka) in *. set (tk:=lin3e83_law.tokJ ka (i0K ka+(nn-2)) 2) in *.
 assert (YB:Yy<=Yy*b) by (clear - Y B;nia).
 clearbody Yy b a1 a2 a3 tk. clear - H YB Y. lia.
Qed.
Theorem entryK_upper m : Nat.even m=false ->
 entryK m<=hBound (S m+2)+29*Z.of_nat (qE m)+60.
Proof.
 intro Em. unfold entryK.
 set (u:=lin3e91_chain.Fb1R m).
 destruct (eb_seq m u Em) as (Q1 & _ & _ & Q4 & _ & _ & Q7 & _). cbv zeta in Q1,Q4,Q7.
 pose proof (costL_pos m u Em) as Cp.
 pose proof (hOf_upper (S m+2) (nnE m)) as Hu.
 pose proof (lin3e112_cls.SW_le (qE m)) as Sw.
 assert (Cl:(clS (scE m u) (WcE m)<=9*qE m+20)%nat).
 { cbn [clS]. rewrite lin3e136_gap.cl_P by (discriminate || reflexivity).
   pose proof (lin3e35_cst.cellsW_le (WcE m)) as Cw. rewrite lin3s7_blk.blkN_length in *. cbn [lin3e82_word.hc].
   assert (T:(tlen (kT K1)<=8)%nat) by (cbn;lia). clear - Cw T. lia. }
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (qE m)) ltac:(lia) ltac:(lia)) as Dp.
 clear - Q1 Q4 Q7 Cp Hu Sw Cl Dp. lia.
Qed.
End lin3h21_entry.

Module lin3v17_lopen.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e225_path lin3e226_space lin3e20_zone lin3e223_place lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition handFacts n (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) : Prop :=
 let ka:=level n in let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let M:=ka-6 in let f:=farX e C (ka-4) in
 forall kd hd y len,Pr kd hd y len ->
  lin3f83_class.kinds8 kd hd /\ exists v,y=S v /\ (lin3e249_guard.scales5 f v /\ f<=2*v) /\
   2*rowP C (S (S M))+9<=2+v+f /\ 2+v+f+5<=rowP C (S (S (S M))) /\
   (forall G b:nat,(Z.of_nat G<=Z.of_nat len+8*p4 y+lin3f77_gap.entryK n)%Z ->
     (Z.of_nat b<=Z.of_nat G+5*Z.of_nat (lin3e225_path.childP n))%Z -> (Z.of_nat b<p4 (f-3))%Z).
End lin3v17_lopen.

Module lin3v22_cap.
Import lin3e257_measured lin3e668_law lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end
 lin3e137_cnt lin3e93_sweep.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall lin3e223_place.upperP.
Lemma behind_above k z : lin3f34_rows.behindRows k z=lin3i48_shape.aboveRows k z.
Proof.
 induction z as [|z IH];[reflexivity|].
 unfold lin3f34_rows.behindRows in *. rewrite List.seq_S,List.map_app,IH. reflexivity.
Qed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma entry_fit n : 7<=level n -> Nat.even (S n)=false ->
 (lin3f77_gap.entryK (S n)<=lin3e93_sweep.p4 (2*P0K (level n)+5))%Z.
Proof.
 intros K7 Ev.
 pose proof (lin3h21_entry.entryK_upper (S n) Ev) as H.
 replace (S (S n)+2) with (level n) in H by (unfold level;lia).
 pose proof (lin3e112_cls.qE_pk (S n) Ev) as QE. pose proof (lin3v19_floor.lp_pow (S (S (S n)))) as LP.
 replace (S (S (S (S n)))) with (level n) in LP by (unfold level;lia).
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 unfold lin3h21_entry.hBound in H.
 rewrite lin3e93_sweep.p4_eq.
 assert (EW:(4^Z.of_nat (level n)=Z.of_nat (4^level n))%Z) by (rewrite Nat2Z.inj_pow;reflexivity).
 rewrite EW in H. clear EW.
 assert (E:Z.of_nat (2*P0K (level n)+5)=(2*Z.of_nat (P0K (level n))+5)%Z) by lia. rewrite E. clear E.
 assert (Q2:(Z.of_nat (lin3e112_cls.qE (S n))<=16*Z.of_nat (4^level n)+13)%Z) by (clear - LP PP QE;lia).
 assert (W2:(Z.of_nat (4^level n)<=Z.of_nat (P0K (level n)))%Z) by lia.
 assert (W4:4^1<=4^level n) by (apply Nat.pow_le_mono_r;lia). change (4^1) with 4 in W4.
 assert (P1:(20<=Z.of_nat (P0K (level n)))%Z) by lia.
 revert H Q2 W2 P1.
 generalize (lin3f77_gap.entryK (S n)),(Z.of_nat (lin3e112_cls.qE (S n))),(Z.of_nat (4^level n)),(Z.of_nat (P0K (level n))).
 clear. intros K qe W p H Q2 W2 P1.
 replace (4^(2*p+5))%Z with (2*2^(4*p+9))%Z.
 2:{ replace (2*p+5)%Z with (Z.succ (2*p+4)) by lia. rewrite Z.pow_succ_r by lia.
     replace (4*p+9)%Z with (Z.succ (2*(2*p+4))) by lia. rewrite Z.pow_succ_r by lia.
     rewrite (Z.pow_mul_r 2 2) by lia. change (2^2)%Z with 4%Z. lia. }
 replace (4*p+9)%Z with ((p+3)+(3*p+6))%Z in * by lia. rewrite Z.pow_add_r in * by (clear - P1;lia).
 pose proof (Z.pow_gt_lin_r 2 (p+3) ltac:(lia) ltac:(lia)) as A0.
 pose proof (Z.pow_le_mono_r 2 40 (3*p+6) ltac:(lia) ltac:(lia)) as B0.
 change (2^40)%Z with 1099511627776%Z in B0.
 set (A:=(2^(p+3))%Z) in *. set (B:=(2^(3*p+6))%Z) in *. clearbody A B.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) B0) as M. clear - H Q2 W2 P1 A0 M. lia.
Qed.
End lin3v22_cap.

Module lin3v23_chain.
Import lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e671_law lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3e112_join lin3f10_guard lin3e714_reserve lin3e787_visit lin3e714_train lin3e696_law
 lin3e668_law lin3e93_sweep lin3e20_zone lin3e756_wide lin3f29_tail lin3f30_ten lin3e584_row lin3e786_test lin3e787_stop lin3e705_end lin3e768_choose
 lin3f27_fold lin3e653_start lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3f29_class lin3f30_class lin3f34_entry
 lin3f45_class lin3f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3f31_ten lin3f85_top lin3i30_top lin3v17_cstep lin3v19_hbot.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lastTurn
 lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL
 lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Section Low.
Variables lowa lowb : nat -> nat.
Definition low10R n hh cb := Nat.max (lowa n) (baseH n hh+cb+lowb n).
Definition endSizeR n hh rc cb (t:bool) u r z (kd:lin3e93_sweep.kd) (hd:nat) y :=
 let k:=level n in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let P2:=Pnx P in
 let m:=finalCall C in let x:=horizonX k in let T:=S (m-x) in
 let D:=dP (profile k (S z)) in
 exists kind N,tailSet t u r k z kind N /\ lin3f83_kind.endKind kind 0 kd hd /\ low10R n hh cb+(3*D+9)+Pnx D+N+6<=y /\
  y<=baseH n hh+cb+3+2*P0K k+rc+m/2+T*(P2+3)+x/2+3*P2+10+rowsGrow (rearRows k z)+(6+3*D+Pnx D+12)+N+8.
Definition childSizeR n z hh rc cb (kd:lin3e93_sweep.kd) (hd y len:nat) : Prop :=
 exists t u r,WkI n z t u /\ endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len.
Definition childOutR n z hh rc cb res (dst:Q*tape) : Prop := endStateM (S n) (childSizeR n z hh rc cb) res dst.
End Low.
End lin3v23_chain.

Module lin3v23_size.
Import lin3e668_law lin3e41_tow lin3e221_loop lin3k_phi lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e93_sweep.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Transparent lin3f27_link.rowGrow lin3e668_law.finalCall.
Theorem child_floorR lowa lowb n z hh rc cb t u r kd hd y :
 let k:=level n in let q:=lastTurn k in
 let T1:=dP (lin3e584_row.profile (S k) (S (S z))) in
 k=z+7 -> Nat.even (S n)=false -> 2*hh<=8*q+42 ->
 lin3v17_cstep.WkI n z t u -> lin3v23_chain.endSizeR lowa lowb n hh rc cb t u r z kd hd y ->
 3*lin3e112_cls.qE (S n)+24<=y /\ lin3v19_floor.resOf n+21<=y /\ 4*T1+4*S z+78<=4*(y-1)+2*P0K (S k).
Proof.
 intros k q T1 K Ev Hh WI (kind & N & TS & _ & Lo & _).
 destruct TS as (s & p & rho & Rh & _ & Fr & _ & EN).
 fold k in Fr,EN,Lo.
 set (T:=dP (lin3e584_row.profile k (S z))) in *.
 destruct Fr as [Es Ep]. subst s p.
 assert (Ulo:lin3e687_row.dbAt k z+19<=u).
 { destruct WI as [Af|(_ & u' & -> & Af)];destruct Af as (L & _);unfold lin3e690_price.lowAt in L;fold k in L;
    [destruct t|];lia. }
 destruct (lin3v05_band.top_facts k z K) as (HF & HT1 & HT2 & HT3 & Hz & FL & P1 & _ & _ & E2).
 cbv zeta in HF,HT1,HT2,HT3,E2. fold T in HT1,HT2,HT3,E2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T in HA.
 pose proof (lin3v05_band.db_closed k z) as HD. fold T in HD.
 assert (U2:2<=u) by lia.
 pose proof (lin3v05_end.tail_any t u r rho (lin3e584_plan.altitude k (S z)) (S (Pnx T)) U2 Rh) as ((NL & _) & _).
 cbv zeta in NL. rewrite <-EN in NL.
 pose proof (lin3v19_floor.base_floor n z hh K Hh) as BF. cbv zeta in BF. fold k T in BF.
 unfold lin3v23_chain.low10R in Lo. cbv zeta in Lo. fold k in Lo.
 assert (Lo2:lin3v19_hbot.baseH n hh+(3*T+9)+Pnx T+N+6<=y).
 { match type of Lo with context[Nat.max ?a ?b] =>
     pose proof (Nat.le_max_r a b) as MX;
     assert (BX:lin3v19_hbot.baseH n hh<=b) by (rewrite <-!Nat.add_assoc;apply Nat.le_add_r);
     revert Lo MX BX;generalize (Nat.max a b),b end.
   intros mx bb Lo MX BX. lia. }
 clear Lo.
 assert (LS:level (S n)=S k) by (unfold k,level;(clear;lia)).
 pose proof (proj1 (lin3i25_sizes.level_far (S n) (level (S n)-4))) as HFar. cbv zeta in HFar.
 pose proof (lin3i25_sizes.rowP_closed (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)) as HR.
 pose proof (lin3v17_lsize.top_is_row (S k) (S z) ltac:(clear - K LS k;lia)) as HT.
 pose proof (lin3i25_sizes.exit_gap (S n)) as HE.
 rewrite LS in HFar,HR,HE. fold T1 in HT. rewrite <-HT in HR.
 assert (ET1:T1=16*T+40+32*4^(5+z)) by exact E2.
 pose proof (lin3e112_cls.qE_pk (S n) Ev) as QE. pose proof (lin3v19_floor.lp_pow (S (S (S n)))) as LP.
 replace (S (S (S (S n)))) with (2+(5+z)) in LP by (unfold k,level in K;(clear - K k;lia)).
 rewrite Nat.pow_add_r in LP. change (4^2) with 16 in LP.
 unfold lin3v19_floor.resOf. rewrite LS. replace (S k-4) with (z+4) in * by (clear - HE HF K LP P1 QE k;lia).
 rewrite <-HR in HFar. clear HR.
 unfold Pnx in Lo2,NL.
 revert Lo2 NL BF HFar HE ET1 QE LP Ulo HA HD HF HT1 P1 Hz.
 generalize (lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (S k))) (z+4)).
 generalize (lin3e226_space.exitSize (S n)),
  (Pnx (lin3e223_place.upperP (S k))),(P0K (S k)),(lin3e112_cls.qE (S n)),(lin3k_phi.Lp (S (S (S n)))),
  (lin3e687_row.dbAt k z),(lin3e584_plan.altitude k (S z)),(lin3v19_hbot.baseH n hh),(4^(5+z)),(P0K k).
 clearbody T T1. clear. intros. clear - BF ET1 HA HD HE HF HFar Hz LP Lo2 NL P1 QE Ulo;lia.
Qed.
Theorem child_floor_stepR lowa lowb n z hh rc cb :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> Nat.even (S n)=false -> 2*hh<=8*q+42 ->
 lin3i25_band.irrBand (S n) (lin3v19_floor.resOf n) /\
 forall t u r kd hd y len,lin3v17_cstep.WkI n z t u ->
  lin3v23_chain.endSizeR lowa lowb n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
  3*lin3e112_cls.qE (S n)+24<=y /\ lin3v19_floor.resOf n+21<=y.
Proof.
 intros k q K Ev Hh. split;[exact (lin3v19_floor.res_band n)|].
 intros t u r kd hd y len WI (ES & _).
 destruct (child_floorR lowa lowb n z hh rc cb t u r kd hd y K Ev Hh WI ES) as (A & B & _). exact (conj A B).
Qed.
End lin3v23_size.
