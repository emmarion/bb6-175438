(* lin3xz1_drops (stage lin3xz1; written by work/lin3xz1/gen6.py from lin3xv7_read, lin3xx7_read, lin3xw4_read): THE STRIPS OF AN EVEN MISSED DATE READ FROM THE FRONT F1 (K1, head 0), any floor f (lin3xx3_fit.floorOK).
   room_K1 : a word that fits behind KE fits behind K1, with the same residue.   read_drops1 : the markers stay on K1, the word is lin3v07_marg.short_word; exit K1, head 0.
   low_read_slot1 : the slot of the strips below AP: THE SAME EXIT FRONT as from FE (lin3xw4_read.frontD). *)
From L3 Require lin3xx3_fit lin3xw8b_num lin3xs6_z_i42_link lin3h97_link lin3xs6_z_v07_marg lin3v07_marg lin3v07_zero lin3e98_frz0 lin3e51_wakef lin3e126_foldz lin3w58_band lin3w11_rows lin3xx7_read lin3xw4_read lin3xw4_num lin3xu9_price lin3b1_jump lin3e0_fastphi.
From L3 Require lin3f79_base lin3xv7_num.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3d25_train lin3e0_fastphi lin3e111_int lin3e35_hcr lin3x11_debris.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot lin3e735_full lin3xs6_z_e735_full lin3v07_zero lin3xs6_z_v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e77_real lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3xs6_z_e714_train lin3e714_reserve lin3xs6_z_e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3ya8_z_xb8_zeron.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
From L3 Require lin3xu3_num.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xu3_core.
From L3 Require Import lin3ya8_z_xu3_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation floorOK := lin3xx3_fit.floorOK.
Local Notation floor_le := lin3xx3_fit.floor_le.
Local Notation cost_f := lin3xx3_fit.cost_f.
Lemma half_floor P : 512<=P -> floorOK P (P/2).
Proof. intro L. pose proof (lin3xw8b_num.F_half P L) as F. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). split;[exact L|]. split;[apply Nat.div_le_lower_bound;lia|]. split;[lia|lia]. Qed.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation fK := lin3f27_link.fK.
Local Notation sH := lin3h97_link.sH.
Local Notation markFit := lin3xv7_read.markFit.
Local Notation half_le := lin3xv7_read.half_le.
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
 { unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq. lia. }
 assert (Le:(Z.of_N (LpN (p-1))<=Z.of_N (LpN p))%Z) by lia.
 assert (Ch:(N.of_nat (lin3e51_wakef.fzcl p)<=8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 assert (Gg:(lin3e126_foldz.bneedG p<=g)%N) by lia.
 split.
 - unfold lin3e126_foldz.bchkG. rewrite (proj2 (Nat.leb_le 3 p) ltac:(lia)),(proj2 (N.leb_le _ _) Ch),(proj2 (N.leb_le _ _) Gg). reflexivity.
 - split;[|lia]. rewrite <-Gr. unfold lin3e105_skel.rN. f_equal.
   replace (g-lin3e126_foldz.bneedG p)%N with ((g-lin3v07_zero.bnE p)+2*(LpN p-LpN (p-1))*4)%N by lia. apply N.Div0.mod_add.
Qed.
Lemma marks_run1 r P f ms : (1<=r)%Z -> floorOK P f -> Forall (fitF P f) ms -> forall q b s,64<=q -> q+length ms<=limit P -> margin r (p4 (Pnx P)) K1 0 q b s ->
 forall G,fitF P f G -> rN G=0 -> S (q+length ms)<=limit P ->
 exists o l e,StepM s o l e /\ margin r (p4 (Pnx P)) K1 0 (S (q+length ms)) 0 e /\ forall T,den (trailRuns (ms++[G]) T) 0inf=o (den T 0inf).
Proof.
 intros R Fo All. pose proof Fo as (L & Fl1 & Fl2 & _). set (C:=Pnx P) in *. pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1.
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 induction All as [|m ms Hm All IH];intros q b s Q Lim H G Hg G0 Lim2.
 - pose proof (cost_f P f q Fo ltac:(cbn [length] in Lim;lia)) as B. unfold fitF in Hg. fold C in Hg.
   destruct (bank_marker r (p4 C) K1 0 q b s G R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;pose proof (BQ_ge q);destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   rewrite G0 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
   do 2 eexists. exists a. split;[exact (vitemVM_ok _ _ _ It)|]. split;[cbn [length];rewrite Nat.add_0_r;exact V|]. intro T. reflexivity.
 - cbn [length] in Lim,Lim2|-*. pose proof (cost_f P f q Fo ltac:(lia)) as B. pose proof Hm as Hm'. unfold fitF in Hm'. fold C in Hm'.
   destruct (bank_marker r (p4 C) K1 0 q b s m R ltac:(lia) X1 Q ltac:(discriminate) H ltac:(unfold mkGc;pose proof (BQ_ge q);destruct b as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (a & E & V).
   assert (It:vitemV s (VW (WM m))=Some a) by exact E.
   destruct (IH (S q) _ a ltac:(lia) ltac:(lia) V G Hg G0 ltac:(lia)) as (o & l & e & S1 & M1 & D1).
   do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ It) S1)|].
   split;[replace (q+S (length ms)) with (S q+length ms) by lia;exact M1|]. intro T. cbn [app trailRuns den]. rewrite D1. reflexivity.
Qed.
Theorem read_drops1 mg P f m0 ms p G g1 r q s : 976<=P -> floorOK P f -> (Z.of_N g1<=64*p4 (Pnx P)+10*Z.of_nat P+20)%Z -> rOK mg -> rOK (mg+1) -> Forall (fitF P f) (m0::ms) -> fitF P f G -> rN G=0 ->
 P/2<=p -> p+length (m0::ms)=2*P+3 -> lin3xv7_num.roomAt P p g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 0 (q+2*P+6) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros L Fo Up R0 R1 All Hg G0 Ph Sum Rm Q Lim H. pose proof Fo as (_ & Fl1 & Fl2 & _). destruct (room_K1 P p g1 r L Ph Rm Up) as (Gb & Gr & Gp). set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (floor_le P f Fo) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=p4 f)%Z) by (intros j J;apply (cost_f P f);[exact Fo|lia]).
 inversion_clear All as [|? ? Hm Rest]. unfold fitF in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) K1 0 (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. unfold stateG in H. cbn [fst snd fK sH] in H.
   pose proof (lift_any mg (p4 P) C K1 0 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
   exact (bank_marker (mg+1) (p4 C) K1 0 q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run1 (mg+1) P f ms R Fo Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (H488:488<=P/2) by (apply Nat.div_le_lower_bound;lia).
 assert (Six:(p4 f<=Z.of_N (6*LpN (p-1)))%Z /\ (Z.of_N (6*LpN (p-1))+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L (p-1)) as E. rewrite <-p4_eq in E. replace (S (p-1)) with p in E by lia. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono f p ltac:(lia)) as M2.
   pose proof (big_price p ltac:(lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2.
 destruct (lin3xs6_z_v07_marg.short_word (mg+1) C p 0 u 0 b g1 R1 ltac:(unfold C,Pnx;lia) ltac:(unfold C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia) ltac:(lia) ltac:(lia) (proj2 Six) Gb ltac:(rewrite U;unfold C in *;lia) (or_introl eq_refl) H2) as (c & S4' & H3).
 pose proof (lin3v07_marg.short_motion _ _ _ _ S4') as S4.
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ It) (StepM_trans _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6) with (u+p+2) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (lia). reflexivity.
Qed.
From L3 Require Import lin3e41_tow.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xx7_strip lin3xv7_root lin3xw4_read lin3xw4_num lin3xw4_visit lin3xv7_three lin3xv7_root lin3xv7_read lin3f23_bottom lin3e723_intro lin3e722_price lin3e271_full lin3e42_fast lin3e39_sz lin3h97_link.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.

Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation vitemVM_ok := lin3i03_meter.vitemVM_ok.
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
Local Notation grow1 b := (match b with None => 2*P+6 | Some _ => 4*P+12 end).
Theorem low_read1 mg g r y s : r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z -> lin3xx7_read.roomFor P j x g r ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s ->
 exists o l e,StepM s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 0 (y+2*P+6) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xx7_read.low_facts P h j x Rg Ch M4 X3 H2 J J2 W X0 Cap Sl On) as Fa. pose proof (proj1 Rg) as Big. unfold lin3xx7_read.roomFor in Rm.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 pose proof (lin3xv7_num.rung_rest P j n T g r ltac:(lia) ltac:(lia) N R4 Gu (proj1 Cb) Rm) as Rs. subst q.
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (P-j+(P-n)+n+3) with (S (2*P+2-j)) by lia.
 exact (read_drops1 mg P (P/2) m0 ms (2*P+2-j) _ _ r y s Big (half_floor P ltac:(lia)) ltac:(exact (rung_up P j g n T ltac:(lia) N ltac:(lia) Gu (proj1 Cb))) R0 R1 All Tk T0 ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Theorem low_read_slot1 mg g b y s : lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xx7_read.lowRead P j x g b -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG (mg+1) (Pnx P) (lin3xw4_read.frontD b,3) (y+grow1 b) e /\
  forall R,den (cascadeBack P j x g (runsB P b R)) 0inf=o (den R 0inf).
Proof.
 intros R0 R1 (Gu & Rd) Y Lim Fr. pose proof (proj1 Rg) as Big. destruct b as [gf|].
 - destruct Rd as (Rm & Pb & Rb).
   destruct (low_read1 mg g 1 y s ltac:(lia) Gu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
   assert (R:(1<=mg+1)%Z) by (unfold lin3xs6_z_f10_guard.rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 0 (y+2*P+6) e1 gf ltac:(lia) R ltac:(lia) M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (vitemVM_ok _ _ _ It))|]. split.
   + unfold lin3xw4_read.frontD. replace (y+(4*P+12)) with (y+2*P+6+0+(2*P+3)+3) by lia. exact End.
   + intro R'. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - destruct (low_read1 mg g 3 y s ltac:(lia) Gu Rd R0 R1 Y Lim Fr) as (o & l & e & S1 & M1 & D1).
   exists o,l,e. split;[exact S1|]. split;[|exact D1]. unfold lin3xw4_read.frontD. replace (y+(2*P+6)) with (y+2*P+6) by lia. exact M1.
Qed.
End Low.
