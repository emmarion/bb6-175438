(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall
 e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final
 e448_to_f23_slots e491_to_e706_join e499_to_e512_hit e51_to_e111_item e51_to_e93_frz e565_to_exv_law e648_to_x93_return e650_to_xv4_visit
 e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space
 e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e766_to_xt2_walk e774_to_xf2_cut e775_to_xu2_fall
 e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step e93_to_e612_life ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read
 f14_to_v07_marg f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i04_to_x47_face
 i12_to_w12_guards i24_to_x05_three m1_to_m2_reent v07_to_xb8_zeron w22_to_xh1_guard w27_to_xt0_tall w58_to_xs8_ladfold x07_to_x29_debris
 x11_to_xv9_layers x11_to_xx1_num x48_to_xw8b_two xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xs7_to_xw4_visit xv7_to_ya4_miss1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3xz1_drops.
(* The strips of an even missed date read from the front F1 by either register x0 (at0, f1Read below), any floor f (lin3xx3_fit.floorOK).
   room_K1 : a word that fits behind KE fits behind K1, with the same residue.   read_drops1 : the markers stay on K1, the word is lin3v07_marg.short_word; exit K1.
   low_read_slot1 : the slot of the strips below AP: the same exit front as from FE (lin3xw4_read.frontD). *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle
 lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw
 lin3e735_band lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep lin3xu3_core.
Local Notation floorOK := lin3xx3_fit.floorOK.
Local Notation floor_le := lin3xx3_fit.floor_le.
Local Notation cost_f := lin3xx3_fit.cost_f.
Local Opaque p4 BQ.
Lemma half_floor P : 512<=P -> floorOK P (P/2).
Proof. intro L. pose proof (lin3xw8b_num.F_half P L) as F. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). split;[exact L|]. split;[apply Nat.div_le_lower_bound;lia|]. split;[lia|lia]. Qed.
(* The front F1 of both registers: x0 = 0 the child (StepOKL, head digit 1 on K1), x0 >= 1 pinch, fold and line (StepM, head digit 0), as lin3xu3_core.StepX; the head digit on K1 is 1-x0.
   at0 : a register on a front, residue 3;   f1Read, eRead : the slot S0 is read from F1, from KE or KV (frontX), exit front f, at most 4P+13 later. *)
Local Notation stateG := lin3i42_link.stateG.
Definition at0 (x0:nat) mg P f q s : Prop := match x0 with 0 => lin3f27_link.frontAt mg P f q s | _ => stateG mg P (f,3) q s end.
Definition reads (x0 P:nat) mg f (S0:list run->list run) (y:nat) (s:sst) : Prop := exists o l e y1,StepX x0 s o l e /\ at0 x0 (mg+1) (Pnx P) f y1 e /\ y<=y1 /\ y1<=y+4*P+13 /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Definition f1Read (x0 P:nat) mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s -> reads x0 P mg f S0 y s.
Definition eRead (x0 P:nat) mg f S0 : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> frontX x0 mg P y s -> reads x0 P mg f S0 y s.
Lemma shortX x s p g a : lin3v07_marg.vshort s p g=Some a -> StepX x s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. destruct x;[exact (lin3x48_law.vshort_okL _ _ _ _ H)|exact (lin3v07_marg.short_motion _ _ _ _ H)]. Qed.
(* the room of a word behind K1 (bneedG) follows from its room behind KE (bnE): the two differ by a multiple of 8 *)
Lemma room_K1 P p g r : 976<=P -> P/2<=p -> lin3xv7_num.roomAt P p g r -> (Z.of_N g<=64*p4 (Pnx P)+10*Z.of_nat P+20)%Z ->
 lin3e126_foldz.bchkG p g=true /\ rN (g-lin3e126_foldz.bneedG p)=r /\ (p4 P<=Z.of_N (g-lin3e126_foldz.bneedG p)<=64*p4 (Pnx P))%Z.
Proof.
 intros L Ph (Gb & Gr & Gp) Up. assert (P4:400<=p /\ P<=2*p+1) by (assert (488<=P/2) by (apply Nat.div_le_lower_bound;lia);pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
 destruct (lin3w58_band.fzcl_m4 p ltac:(lia)) as (z & Fz & Fl).
 pose proof (lin3e98_frz0.frz_room0 p) as F0. rewrite <-lin3e51_wakef.fzcl_eq in F0.
 pose proof (lin3e35_kap.LpN_lin (p-1)) as D1. pose proof (lin3e35_hcr.pow4_L (p-1)) as E1. pose proof (lin3e35_hcr.pow4_L p) as E2.
 assert (Pw:(1000*Z.of_nat p<=4^Z.of_nat (S (p-1)))%Z).
 { replace (Z.of_nat (S (p-1))) with (8+(Z.of_nat p-8))%Z by lia. rewrite Z.pow_add_r by lia. change (4^8)%Z with 65536%Z. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p-8) ltac:(lia) ltac:(lia)). lia. }
 assert (Mo:(4^Z.of_nat (S (p-1))<=4^Z.of_nat (S p))%Z) by (apply Z.pow_le_mono_r;lia).
 assert (EN:Z.of_N (lin3v07_zero.bnE p)=(8*Z.of_N (LpN p)+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z).
 { unfold lin3v07_zero.bnE. rewrite lin3b1_jump.LpN_eq. lia. }
 assert (EG:Z.of_N (lin3e126_foldz.bneedG p)=(8*Z.of_N (LpN (p-1))+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z).
 { unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq. clear - E1 Fl Fz L P4 Pw;lia. }
 assert (Le:(Z.of_N (LpN (p-1))<=Z.of_N (LpN p))%Z) by lia.
 assert (Ch:(N.of_nat (lin3e51_wakef.fzcl p)<=8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 assert (Gg:(lin3e126_foldz.bneedG p<=g)%N) by lia.
 split.
 - unfold lin3e126_foldz.bchkG. rewrite (proj2 (Nat.leb_le 3 p) ltac:(lia)),(proj2 (N.leb_le _ _) Ch),(proj2 (N.leb_le _ _) Gg). reflexivity.
 - split;[|(clear - E1 E2 EG EN Fl Fz Gg Gp L Mo P4 Pw Up;lia)]. rewrite <-Gr. unfold lin3e105_skel.rN. f_equal.
   replace (g-lin3e126_foldz.bneedG p)%N with ((g-lin3v07_zero.bnE p)+2*(LpN p-LpN (p-1))*4)%N by lia. apply N.Div0.mod_add.
Qed.
Lemma marks_run1 x0 r P f ms : (1<=r)%Z -> floorOK P f -> Forall (fitF P f) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) K1 (1-x0) q b s ->
 forall G,fitF P f G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepX x0 s o l e /\ margin r (p4 (Pnx P)) K1 (1-x0) (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros R Fo All. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 induction All as [|m ms Hm All IH];intros q b s Q Lim H G Hg G0 Lim2.
 - pose proof (cost_f P f q Fo ltac:(cbn [length] in Lim;lia)) as B. unfold fitF in Hg. fold C in Hg.
   destruct (bank_marker r (p4 C) K1 (1-x0) q b s G R ltac:(clear - B C Hf Mono;lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;pose proof (BQ_ge q);destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));(clear - B C H0 Hg Q;lia)) ltac:(clear - C Hg;lia)) as (a & E & V).
   rewrite G0 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
   do 2 eexists. exists a. split;[exact (itemX x0 _ _ _ It)|]. split;[cbn [length];rewrite Nat.add_0_r;exact V|]. intro T. reflexivity.
 - cbn [length] in Lim,Lim2|-*. pose proof (cost_f P f q Fo ltac:(lia)) as B. pose proof Hm as Hm'. unfold fitF in Hm'. fold C in Hm'.
   destruct (bank_marker r (p4 C) K1 (1-x0) q b s m R ltac:(clear - B C Hf Mono;lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;pose proof (BQ_ge q);destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));(clear - B C H0 Hm' Q;lia)) ltac:(clear - C Hm';lia)) as (a & E & V).
   assert (It:vitemV s (VW (WM m))=Some a) by exact E.
   destruct (IH (S q) _ a ltac:(lia) ltac:(lia) V G Hg G0 ltac:(lia)) as (o & l & e & S1 & M1 & D1).
   do 2 eexists. exists e. split;[exact (StepX_trans x0 _ _ _ _ _ _ _ (itemX x0 _ _ _ It) S1)|].
   split;[replace (q+S (length ms)) with (S q+length ms) by lia;exact M1|]. intro T. cbn [app trailRuns den]. rewrite D1. reflexivity.
Qed.
Theorem read_drops1 x0 mg P f m0 ms p G g1 r q s : 976<=P -> floorOK P f -> (Z.of_N g1<=64*p4 (Pnx P)+10*Z.of_nat P+20)%Z -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (q+2*P+6) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros L Fo Up R0 R1 All Hg G0 Ph Sum Rm Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). destruct (room_K1 P p g1 r L Ph Rm Up) as (Gb & Gr & Gp). set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (cost_f P f);[exact Fo|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold fitF in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) K1 (1-x0) (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'.
   pose proof (lift_any mg (p4 P) C K1 (1-x0) q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 (1-x0) q 3 s m0 R ltac:(clear - C Gp Hf Mono S0' X1;lia) X1 ltac:(clear - L Q0;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];(clear - C Gp Hf Hm S0';lia)) ltac:(clear - C Hm;lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run1 x0 (mg+1) P f ms R Fo Rest (S q) _ a ltac:(unfold C,Pnx in Q;(clear - L Q0;lia)) ltac:(clear - L Lim Sum;lia) H1 G Hg G0 ltac:(clear - L Lim Sum;lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (H488:488<=P/2) by (apply Nat.div_le_lower_bound;lia).
 assert (Six:(p4 f<=Z.of_N (6*LpN (p-1)))%Z /\ (Z.of_N (6*LpN (p-1))+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L (p-1)) as E. rewrite <-p4_eq in E. replace (S (p-1)) with p in E by lia. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono f p ltac:(lia)) as M2.
   pose proof (big_price p ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2.
 destruct (lin3v07_marg.short_word (mg+1) C p (1-x0) u 0 b g1 R1 ltac:(unfold C,Pnx;(clear - L;lia)) ltac:(unfold C,Pnx;(clear - H488 L Ph Sum;lia)) ltac:(unfold C,Pnx in Q;(clear - L Q0 u;lia)) ltac:(clear - C L L1 Lim Sum u;lia) ltac:(clear - B1 C Six u;lia) (proj2 Six) Gb ltac:(rewrite U;unfold C in *;(clear - B2 Gp Hf;lia)) (or_introl eq_refl) H2) as (c & S4' & H3).
 pose proof (shortX x0 _ _ _ _ S4') as S4.
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans x0 _ _ _ _ _ _ _ (itemX x0 _ _ _ It) (StepX_trans x0 _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6) with (u+p+2) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (lia). reflexivity.
Qed.
Import lin3r_rules lin3e9_unit lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law lin3e699_guard
 lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk
 lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Lemma rung_up P j g n T : (j<P)%nat -> (1<=n<=P)%nat -> (2<=P)%nat -> (Z.of_N g<=64*lin3e93_sweep.p4 (Pnx P))%Z -> (0<=shortCost (P+(P-n)) n T)%Z ->
 (Z.of_N (lin3xv7_num.restRung g (P-j+(P-n)) n T)<=64*lin3e93_sweep.p4 (Pnx P)+10*Z.of_nat P+20)%Z.
Proof.
 intros J N P2 G C0. unfold lin3xv7_num.restRung.
 destruct (lin3xu9_price.cost_sum (P+(P-n)) n T ltac:(lia)) as (_ & (_ & E0) & _). destruct (lin3xu9_price.cost_sum (P-j+(P-n)) n T ltac:(lia)) as (_ & (E1 & _) & _).
 rewrite (lin3xv7_num.shortE_strip P n T j ltac:(lia) ltac:(lia) P2) in *. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia.
Qed.
Section Low.
Variables (P h j:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : (x mod 4=3)%Z.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+j<P)%nat.
Hypothesis J2 : (j<=P/2)%nat.
Hypothesis W : windowed P h x.
Hypothesis X0 : (0<=x)%Z.
Hypothesis Cap : (x<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P x e a b.
Hypothesis On : onStrip P j x.
Local Notation grow1 x0 b := (match b with None => 2*P+6 | Some _ => 4*P+12+(1-x0) end).
Theorem low_read1 x0 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xx7_read.roomFor P j x g r ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xx7_read.low_facts P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On) as Fa. pose proof (proj1 Rg) as Big. unfold lin3xx7_read.roomFor in Rm.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(clear - Big;lia) ltac:(clear - H2 J;lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-j+(P-n)+n+3) with (S (2*P+2-j)) by (clear - Big H2 J N;lia).
 exact (read_drops1 x0 mg P (P/2) m0 ms (2*P+2-j) _ _ r y s Big (half_floor P ltac:(clear - Big;lia)) ltac:(exact (rung_up P j g n T ltac:(clear - H2 J;lia) N ltac:(clear - Big;lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(clear;lia));(clear - Big H J2;lia)) ltac:(rewrite Lm;(clear - Big H2 J;lia)) Rs Y Lim Fr).
Qed.
Theorem low_read_slot1 x0 mg g b y s : lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_read.lowRead P j x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ at0 x0 (mg+1) (Pnx P) (lin3xw4_read.frontD b) (y+grow1 x0 b) e /\
  forall R,den (cascadeBack P j x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (low_read1 x0 mg g 1 y s ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3f10_guard.rOK in R1;lia).
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (y+2*P+6) e1 gf (Nat.le_sub_l 1 x0) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans x0 _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x0 _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+12+(1-x0))) with (y+2*P+6+(1-x0)+(2*P+3)+3) by lia. destruct x0;exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (low_read1 x0 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6) by lia. destruct x0;exact M1.
Qed.
End Low.
End lin3xz1_drops.

Module lin3xz1_read1.
(* The slot of a missed (leaning) row read from the front F1 (K1) by either register x0 <= 1 (lin3xz1_drops.at0: 0 the child, 1 pinch, fold and line), any floor f of the markers.
   first_train1 : markers and a train, K1 -> KE;   fee_train1 : the fee's train, KE -> KV;   two_trains1 : both;   word_end1, word_endV : the older word behind KE, behind KV;
   lean_one     : the whole slot; exit front front1 (None,None -> FE; fee -> FV; word, both -> F1).  Needed when no layer lies between the saved gaps and the slot (date + 1 = last date). *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e227_upper lin3e525_tick
 lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3h97_link
 lin3i03_meter lin3i42_link lin3xv4_read lin3xu3_core lin3xz1_drops.
Local Notation endRes := lin3exi_bottom.endRes.
Local Opaque p4 BQ.
Definition front1 (a b:option N) : front := match a,b with None,None => FE | Some _,None => FV | _,_ => F1 end.
Lemma marks_h r X V h gs : (1<=r)%Z -> (64<=X)%Z -> (V<=X)%Z -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,64<=q -> (forall j,j<=length gs -> (BQ (q+j)<=V)%Z) -> margin r X K1 h q b s ->
 exists d,vtrain s gs=Some d /\ margin r X K1 h (q+length gs) (endRes b gs) d.
Proof.
 intros R Y VX F. induction F as [|g gs Hg F IH];intros q b s Q Co M.
 - exists s. split;[reflexivity|]. cbn [length lin3exi_bottom.endRes]. rewrite Nat.add_0_r. exact M.
 - pose proof (Co 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0.
   assert (Z0:(mkGc K1 b q<=Z.of_N g)%Z) by (pose proof (BQ_ge q);unfold mkGc;destruct b as [|[|[|[|[|b]]]]];lia).
   destruct (bank_marker r X K1 h q b s g R ltac:(lia) Y Q ltac:(discriminate) M Z0 ltac:(lia)) as (d & E & D).
   destruct (IH (S q) (rN g) d ltac:(lia) ltac:(intros j J;replace (S q+j) with (q+S j) by lia;apply Co;cbn [length];lia) D) as (e & E1 & D1).
   exists e. cbn [vtrain length lin3exi_bottom.endRes]. rewrite E. split;[exact E1|]. replace (q+S (length gs)) with (S q+length gs) by lia. exact D1.
Qed.
Section Train.
Variables (x0 P f:nat).
Hypothesis X01 : x0<=1.
Local Notation transX := (StepX_trans x0).
Lemma nilX s : StepX x0 s (fun r=>r) 0 s.
Proof. destruct x0;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|exact (trainM_ok [] s s eq_refl)]. Qed.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Theorem first_train1 K (g0:N) gs (r0:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> length (g0::gs)+K<=4*P -> fitF P f r0 ->
 rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) KE x0 (q+(length (g0::gs)+K+3-x0)) (rN r0) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) T)) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Fit Last Kb Sum Rf O0 O1 Q Lim H. set (C:=Pnx P) in *. cbn [length] in Sum|-*. assert (R:(1<=mg+1)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. assert (Q64:64<=q) by (unfold C,Pnx in Q;lia).
 inversion_clear Fit as [|? ? F0 Fg]. unfold lin3xx3_fit.fitF in F0,Rf. fold C in F0,Rf.
 pose proof (Cost 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (BQ_ge q) as B0.
 assert (Mk:exists a,vmk s g0=Some a /\ margin (mg+1) (p4 C) K1 (1-x0) (S q) (rN g0) a).
 { pose proof (lift_any mg (p4 P) C K1 (1-x0) q 3 s O0 (p4_nonneg P) ltac:(unfold C,Pnx in Q|-*;lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 (1-x0) q 3 s g0 R ltac:(lia) X1 Q64 ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)). }
 destruct Mk as (a & E0 & H0).
 destruct (marks_h (mg+1) (p4 C) (p4 f) (1-x0) gs R X1 ltac:(clear - C Hf Mono;lia) ltac:(eapply Forall_impl;[|exact Fg];intros z Hz;exact Hz) (S q) (rN g0) a ltac:(clear - Q64;lia)
   ltac:(intros j J;replace (S q+j) with (q+S j) by (clear;lia);apply Cost;(clear - J Kb Sum;lia)) H0) as (s1 & E1 & H1).
 pose proof (Last 0) as Lr. cbn [lin3exi_bottom.endRes] in Lr. rewrite Lr in H1.
 destruct (scale_six (mg+1) C K1 (1-x0) K R ltac:(unfold C,Pnx;(clear - Big;lia)) ltac:(discriminate) ltac:(unfold C,Pnx;(clear - Big Kb;lia)) (S q+length gs) s1 ltac:(clear - Q64;lia) ltac:(clear - C LC Lim Sum;lia) H1) as (s2 & E2 & H2).
 set (b:=S (length gs)+K) in *. replace (S q+length gs+K) with (q+b) in H2 by (unfold b;lia). pose proof (Cost b ltac:(unfold b;lia)) as C2.
 destruct (bank_end (mg+1) (p4 C) K1 (1-x0) (q+b) s2 r0 KE x0 (3+(q+b)-x0) R ltac:(clear - C C2 Hf Mono b;lia) X1 ltac:(clear - Kb Q64 b;lia) ltac:(discriminate) H2 ltac:(clear - C C2 Rf b;lia) ltac:(clear - C Rf;lia) ltac:(destruct x0 as [|[|x']];[reflexivity|reflexivity|exfalso;clear -X01;lia])) as (s3 & E3 & H3).
 replace (3+(q+b)-x0) with (q+(b+3-x0)) in H3 by lia.
 assert (Y1:vobj s (OA ((g0::gs)++dtsN K) r0)=Some s3) by (cbn [vobj app vtrain];rewrite E0,vtrain_app,E1,E2;exact E3).
 do 2 eexists. exists s3. split;[exact (lin3ya4_miss1.trainX x0 _ _ _ _ Y1)|]. split;[exact H3|].
 intro T. rewrite (view_unit (g0::gs) K r0 _ ltac:(clear - Kb;lia)). reflexivity.
Qed.
(* the fee's train behind a register on KE *)
Theorem fee_train1 n (fee:N) mg q s : f+1<=n<=P -> fitF P f fee -> rOK mg -> 64<=q -> q+(2*P+12)<=limit P -> margin mg (p4 (Pnx P)) KE x0 q 2 s ->
 exists o l e,StepX x0 s o l e /\ margin mg (p4 (Pnx P)) KV x0 (q+n+3) (rN fee) e /\ forall T,den (runsA n (Some fee) T) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & Fl2 & _). assert (Fl3:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 intros Nb Fe O1 Q Lim H3. set (C:=Pnx P) in *. assert (R:(1<=mg)%Z) by (unfold rOK in O1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (lin3xx3_fit.floor_le P f Fo) as Hf.
 pose proof (lin3e714_train.big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Cost:forall j,j<=2*P+12 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (lin3xx3_fit.cost_f P f);[exact Fo|lia]).
 pose proof (lin3f27_link.limit_mono P C ltac:(unfold C,Pnx;lia)) as LC. unfold lin3xx3_fit.fitF in Fe. fold C in Fe.
 pose proof (Cost n ltac:(lia)) as C5.
 destruct (scale_six mg C KE x0 n R ltac:(unfold C,Pnx;lia) ltac:(discriminate) ltac:(unfold C,Pnx;lia) q s ltac:(lia) ltac:(lia) H3) as (s4 & E4 & H4).
 destruct (bank_end mg (p4 C) KE x0 (q+n) s4 fee KV x0 (3+(q+n)) R ltac:(clear - C C5 Hf Mono;lia) X1 ltac:(clear - Fl1 Nb Q;lia) ltac:(discriminate) H4 ltac:(clear - C C5 Fe;lia) ltac:(clear - C Fe;lia) eq_refl) as (s5 & E5 & H5).
 replace (3+(q+n)) with (q+n+3) in H5 by lia.
 assert (Y2:vobj s (OA ([]++dtsN n) fee)=Some s5) by (cbn [vobj app];rewrite E4;exact E5).
 do 2 eexists. exists s5. split;[exact (lin3ya4_miss1.trainX x0 _ _ _ _ Y2)|]. split;[exact H5|].
 intro T. change (runsA n (Some fee) T) with (trailRuns [] (runsA n (Some fee) T)). rewrite (view_unit [] n fee _ ltac:(lia)). reflexivity.
Qed.
Theorem two_trains1 K n (g0:N) gs (r0 fee:N) mg q s : Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=K<=2*P -> f+1<=n<=P -> length (g0::gs)+K+n=2*P+2 ->
 fitF P f r0 -> rN r0=2 -> fitF P f fee -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x0 (q+2*P+8-x0) (rN fee) e /\
  forall T,den (trailRuns (g0::gs) (runsA K (Some r0) (runsA n (Some fee) T))) 0inf=o (den T 0inf).
Proof.
 pose proof Fo as (Big & Fl1 & _). intros Fit Last Kb Nb Sum Rf Rr Fe O0 O1 Q Lim H.
 destruct (first_train1 K g0 gs r0 mg q s Fit Last Kb ltac:(lia) Rf O0 O1 Q Lim H) as (o1 & l1 & s1 & S1 & M1 & D1). rewrite Rr in M1.
 destruct (fee_train1 n fee (mg+1) (q+(length (g0::gs)+K+3-x0)) s1 Nb Fe O1 ltac:(unfold Pnx in Q;(clear - Big Nb Q Sum X01;lia)) ltac:(clear - Big Fl1 Lim Nb Sum;lia) M1) as (o2 & l2 & s2 & S2 & M2 & D2).
 do 2 eexists. exists s2. split;[exact (transX _ _ _ _ _ _ _ S1 S2)|]. split;[replace (q+2*P+8-x0) with (q+(length (g0::gs)+K+3-x0)+n+3) by lia;exact M2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
(* the older word behind KE and behind KV *)
Lemma word_end1 mg b r q s : 976<=P -> P mod 4=0 -> rOK (mg+1) -> lin3xv4_read.wordAt P r b -> Z.to_nat (mg+1-536870912)+(Pnx P+36)<=q -> q+2*P+8<=limit P -> margin (mg+1) (p4 (Pnx P)) KE x0 q r s ->
 exists o l e y,StepX x0 s o l e /\ at0 x0 (mg+1) (Pnx P) (match b with None => FE | Some _ => F1 end) y e /\ q<=y<=q+2*P+6 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros L D4 R1 W Lq Lim M. destruct b as [sv|];cbn [lin3xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb).
   assert (E:exists e y,lin3e136_foldv.vitemV s (lin3e731_render.Bword P sv)=Some e /\ at0 x0 (mg+1) (Pnx P) F1 y e /\ q<=y<=q+2*P+6).
   { destruct x0 as [|[|x']];[| |exfalso;clear -X01;lia].
     - destruct (lin3v23_word.word_from_E0 (mg+1) P sv q s R1 ltac:(lia) D4 Pb Ch Rb Lq Lim M) as (e & X & F). exists e,(q+2*P+5). split;[exact X|]. split;[exact F|lia].
     - destruct (lin3v11_tie.word_from_E (mg+1) P sv q s R1 ltac:(lia) D4 Pb Ch Rb Lq Lim M) as (e & X & F). exists e,(q+2*P+6). split;[exact X|]. split;[exact F|lia]. }
   destruct E as (e & y & X & F & Y). do 2 eexists. exists e,y. split;[exact (itemX x0 _ _ _ X)|]. split;[exact F|]. split;[exact Y|]. intro T. rewrite lin3f23_bottom.frozen_rear. reflexivity.
 - subst r. do 2 eexists. exists s,q. split;[exact (nilX s)|]. split;[clear -M X01;destruct x0 as [|[|x']];[exact M|exact M|exfalso;lia]|]. split;[lia|reflexivity].
Qed.
Lemma word_endV mg b r q s : 976<=P -> rOK (mg+1) -> lin3xv4_read.wordAt P r b -> 65<=q -> q+2*P+4<=limit P -> margin (mg+1) (p4 (Pnx P)) KV x0 q r s ->
 exists o l e y,StepX x0 s o l e /\ at0 x0 (mg+1) (Pnx P) (match b with None => FV | Some _ => F1 end) y e /\ q<=y<=q+2*P+4 /\ forall T,den (runsB P b T) 0inf=o (den T 0inf).
Proof.
 intros L R1 W Lq Lim M. destruct b as [sv|];cbn [lin3xv4_read.wordAt] in *.
 - destruct W as (-> & Pb & Ch & Rb). pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   destruct (lin3ya4_miss1.older_word x0 P X01 ltac:(lia) sv (mg+1) q s Ch Pb Rb R1 Lq ltac:(unfold lin3e723_train.wideEnough;lia) M) as (o & l & e & S0 & M0 & D).
   exists o,l,e,(q+(2*P+3+x0)). split;[exact S0|]. split;[destruct x0;exact M0|]. split;[lia|exact D].
 - subst r. do 2 eexists. exists s,q. split;[exact (nilX s)|]. split;[clear -M X01;destruct x0 as [|[|x']];[exact M|exact M|exfalso;lia]|]. split;[lia|reflexivity].
Qed.
(* The lean rear from F1; its marks and its rest are premises (two bands give them) *)
Theorem lean_one K x G mg a b q s : let g:=Z.to_N (Z.of_N G-4*(lin3e227_upper.tollL P-x)-12) in 976<=P -> P mod 4=0 -> 1<=K<P -> Forall (fitF P f) (sixGap P::lin3xt2_read.tailGs P K x) -> length (lin3xt2_read.tailGs P K x)=P-K+1 -> (forall b0,endRes b0 (lin3xt2_read.tailGs P K x)=2) ->
 fitF P f g -> rN g=rN G -> rOK mg -> rOK (mg+1) -> lin3xv4_read.slotRead P G a b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e y,StepX x0 s o l e /\ at0 x0 (mg+1) (Pnx P) (front1 a b) y e /\ q<=y<=q+4*P+13 /\
  forall T,den (trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) 0inf=o (den T 0inf).
Proof.
 intros g Big D4 KP Fl Ll Lr Rf Rr R0 R1 W Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). clear Fl2.
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;(clear - Big F2 KP;lia)).
 destruct (first_train1 K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q Lim H) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3-x0)) with (q+P+5-x0) in Mg by (clear - Big KP Q X01;lia).
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (fee_train1 P y (mg+1) (q+P+5-x0) e ltac:(clear - Big F2 KP;lia) ltac:(unfold lin3xx3_fit.fitF;(clear - Hh KP Yr;lia)) R1 ltac:(clear - Big KP Q X01;lia) ltac:(clear - Big KP Lim Q;lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (word_endV mg b (rN y) (q+P+5-x0+P+3) e2 Big R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transX _ _ _ _ _ _ _ Run (transX _ _ _ _ _ _ _ Run2 Run3))|]. split;[destruct b;exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (word_end1 mg b (rN G) (q+P+5-x0) e Big D4 R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (transX _ _ _ _ _ _ _ Run Run3)|]. split;[destruct b;exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Train.
End lin3xz1_read1.

Module lin3zg_row.
(* A row (d,r) at a date x whose price is below the toll.  rowCore is what the date records of the single files have in common (rowAt, leanDate, highDate, farDate, missDate, cellDate, cell1).
   marks, old_intact : the ledger below the half marker;  keep_x, layers : the visits up to the deadline;  phase, row_mod : the date in thirds, the price mod 4
   Lean : the price past AP : what the drop costs (drop_nums) and that the lean leaves a slot that both readings take (slot_ok) *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition rowCore d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ (dM d<y)%Z /\ (0<=y)%Z /\ (y<tollL P)%Z.
Lemma half_le x : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms P : lin3e42_fast.RegA P -> (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof. intros (R & _). split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))]. Qed.
Lemma toll_of P y : lin3e42_fast.RegA P -> (100*y<=1066*4^Z.of_nat P)%Z -> (y<tollL P)%Z.
Proof. intros R B. destruct (forms P R) as (_ & T & S0). lia. Qed.
Section Row.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : rowCore d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma ready m : lin3e729_row.readyRow d r i x m.
Proof. pose proof H as (_ & _ & _ & Rd & _). intros _. exact (Rd (Nat.lt_succ_diag_r x)). Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & _ & X12 & _ & A & B). destruct (ready (S x) ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct (forms _ (proj1 H)) as (Fa & Ft & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof (half_le x) as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. clear - B Fa Ft O S0 T;lia.
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & _ & X12 & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof (half_le x) as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia.
Qed.
Lemma phase : exists j s,s<=3 /\ x=lin3e565_seed.thirdDate j+s /\ x mod 4=(1+s) mod 4.
Proof.
 destruct H as (_ & _ & _ & _ & X12 & _). exists (lin3e565_tail.thirdLength x),(x-lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
 destruct (lin3e565_tail.third_tail x ltac:(lia)) as (T1 & T2). split;[lia|]. split;[lia|].
 set (j:=lin3e565_tail.thirdLength x) in *. unfold lin3e565_seed.thirdDate in *. set (s:=x-(9+4*j)) in *.
 replace x with (1+s+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity.
Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Lemma token_big G : lin3e38_sz.RegSz P -> lin3h101_row.tokenGap P G -> lin3e288_reserve.rich P G.
Proof.
 intros Rg (z & ((Lo & _) & _) & ->). pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 Rg);lia)) as Sp. pose proof (p4_nonneg (Pnx P)) as N0.
 unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia.
Qed.
Lemma keep_x a : canKeep d r (S x+a) (savedCount d r (S x) (x/2) a).
Proof.
 pose proof H as (_ & _ & _ & _ & _ & Lo & _). destruct (ready (S x) ltac:(lia)) as (V & L & Rp & Du & _ & Mk).
 exact (lin3e766_growth.restart_visits d r i x V L Rp Du Mk Lo a).
Qed.
Section Last.
Variable m : nat.
Hypothesis Jm : S x<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Lemma pos_all a : a<m-S x -> 0<wideMarker d r (S x+a).
Proof.
 intro Le. destruct (keep_x a) as (_ & _ & Fo & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 pose proof (proj2 (lin3e663_drift.drift d r (S x+a) i (m-1-(S x+a)) D Cap L Fo)) as I0. replace (S x+a+(m-1-(S x+a))) with (m-1) in I0 by lia. lia.
Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof.
 pose proof H as (_ & Pl & _). destruct (ready (S x) ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _).
 intros a Ja. cbv zeta. split;[exact (pos_all a Ja)|]. split;[exact (keep_x a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r. exact (lin3e725_tag.tags_before d r x (x/2) Pl (half_le x) marks).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (keep_x 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d r (S x)) (x/2)) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (keep_x a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d r (S x+a) i D Cap L Fo)) as Dn.
     pose proof (lin3xe5_cut.retreat_two i) as R2. pose proof (pos_all (S a) Ja) as Z0.
     rewrite (Nat.add_succ_r (S x) a) in Z0 |- *. lia.
Qed.
End Last.
Section Lean.
Hypothesis Past : (AP P<y)%Z.
Lemma low_band : (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z.
Proof. pose proof (proj1 (proj1 (proj1 H))) as Bg. destruct (forms _ (proj1 H)) as (A & T & S0). lia. Qed.
Lemma drop_nums : let K:=lin3e716_rear.fall d y in 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-y))%Z.
Proof.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & Tl). destruct (ready (S x) ltac:(lia)) as (_ & _ & _ & _ & Li & Mk).
 destruct (proj2 (lin3e695_drop.aligned_drop d y Li (Mk x (x/2) (le_n _) (le_n _)) (conj Past Tl))) as (B1 & B2 & _). exact (conj B1 B2).
Qed.
Lemma over_of : (867*4^Z.of_nat P<=100*y)%Z -> (lin3xe3_num.overrun P y<=0)%Z.
Proof.
 intro A. pose proof (proj1 (proj1 H)) as R. destruct (forms _ (proj1 H)) as (_ & T & S0).
 unfold lin3xe3_num.overrun. destruct (lin3exi_bottom.size_facts P (proj1 R)) as (w & _ & _ & _ & _ & _ & Sx). rewrite Sx,p4_eq. lia.
Qed.
Hypothesis Ev0 : x mod 2=0 -> (867*4^Z.of_nat P<=100*y)%Z.
Hypothesis Early : forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
(* the slot the lean leaves is one that both readings take: the price past the toll, the slot, its front from the even and from the odd side *)
Theorem slot_ok : let '(_,G,a,b):=lin3e729_caller.returnFields d r x in
 (p4 (P-10)<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z /\ lin3xv4_read.slotRead P G a b /\ lin3xv4_read.frontL b=match x mod 4 with 1 | 2 => FV | _ => F1 end /\ lin3xz1_read1.front1 a b=match x mod 4 with 1 => FE | 2 => FV | _ => F1 end.
Proof.
 pose proof H as (R & Pl & _ & _ & X12 & _ & _ & Tl). pose proof Ev0 as Ev. destruct (ready (S x) ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 destruct phase as (j & s & S3 & Es & Em). destruct (lin3w12_rowg.slot_any d r j s x R D4 L2 S3 Es Early) as (Bg & Fb).
 destruct (forms _ (proj1 H)) as (Fa & Ft & S0). pose proof (conj Past Tl) as (By & By').
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & _ & _ & Sx).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by (clear - Big;lia). apply Z.pow_le_mono_r;unfold Pnx;(clear - Big Ft;lia). }
 pose proof (p4_eq P) as E4. rewrite <-Ew. rewrite <-E4 in *.
 destruct s as [|[|[|[|s]]]];[| | | |exfalso;lia].
 - rewrite Nat.add_0_r in Es. pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as E. rewrite Nat.add_0_r,<-Es,lin3i41_prices.fields_none in E. rewrite E in Bg,Fb|-*.
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as ((A1 & A2) & _). destruct A1 as (A3 & A4).
   split;[lia|]. split;[exact A2|]. rewrite Em. split;reflexivity.
 - assert (E1:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 1) by (unfold lin3e565_seed.thirdDate;(clear;lia)). lia. }
   rewrite (lin3e767_fund.phase_one d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+1) with ((5+2*j)*2) by (clear;lia);apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in Bg,Fb. destruct Bg as (_ & _ & _ & A3). injection Fb as Rn.
   split;[lia|]. split;[|rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[exact A3|exact Rn].
 - pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as E. rewrite <-Es,(lin3i41_prices.fields_word d r j L2) in E.
   assert (Eb:lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r (S (lin3e565_seed.thirdDate j)))) by (apply Early;unfold lin3e565_seed.thirdDate in *;(clear - Es X12;lia)).
   pose proof (lin3xt2_even.middle_big P _ R Eb) as Mb. pose proof (lin3e735_fee.middle_price P _ R D4 Eb) as (Mc & _).
   rewrite E in Bg,Fb|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (A3 & A4) & A5 & A6 & A7).
   pose proof (lin3e38_sz.KR_R _ Rs) as K1. pose proof (lin3e38_sz.UK_R _ Rs) as U1. pose proof (lin3e38_sz.L_A _ Rs) as L1.
   rewrite <-E4 in L1. split;[change (lin3h24_two.ownOf P) with (lin3e735_fee.middleFee P);lia|].
   split;[exact (conj A4 (conj A5 (conj A6 A7)))|rewrite Em;split;reflexivity].
 - assert (E1:x=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)+3).
   { rewrite Es at 2. rewrite (lin3w01_ties.len_of _ j 3) by (unfold lin3e565_seed.thirdDate;lia). lia. }
   rewrite (lin3e768_prior.phase_three d r x E1) in Bg,Fb|-*.
   assert (E2:x mod 2=0) by (rewrite Es;unfold lin3e565_seed.thirdDate;replace (9+4*j+3) with ((6+2*j)*2) by lia;apply Nat.Div0.mod_mul). specialize (Ev E2).
   cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & ((A3 & A4) & A5 & A6 & A7)).
   split;[lia|]. split;[|rewrite Em;split;reflexivity]. split;[exact (lin3e111_int.six_res P)|]. split;[lia|exact (conj A4 (conj A5 (conj A6 A7)))].
Qed.
End Lean.
End Row.
End lin3zg_row.
