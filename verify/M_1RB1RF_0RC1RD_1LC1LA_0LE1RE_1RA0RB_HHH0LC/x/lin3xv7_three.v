(* lin3xv7_three (lin3xv7, 2026-12-25): THE LADDER'S ROOT PART AT C = 3 mod 4.  Same tape as at C = 1; the row's older frozen word (size 2P + 3) stands behind, so the pass goes on through it and leaves on KV (front FV), growth 4P + 13.
   The rest of the fee must hold the rung's word.  three_room: it does when the LOWERED charge A' (= A on rung 0, A - 8 X on rung 1) has 150 A' <= 3999 X: rung 0 up to 399.9 X, and every contact x <= AP on rung 1.
   three_res: the rest is 1 mod 4; lin3xu3_coll.collRest asks 3 mod 4, so the proved collision cell never applies at the root: 399.9 X < 15 A <= 472 X stays open. *)
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
From L3 Require lin3xv7_root lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
Local Open Scope Z_scope.
Lemma seek_top n T v : let '(u,Y,_):=lin3e775_clock.seek n T v in (u=n)%nat -> Y=T.
Proof.
 destruct n as [|n];cbn [lin3e775_clock.seek];[reflexivity|]. destruct (Z.ltb_spec T 0);[reflexivity|].
 pose proof (lin3xu2_seed.seek_le n (4*T-2*scale (S n)) (v+3*T)) as L. destruct (lin3e775_clock.seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w]. cbn [fst] in L. lia.
Qed.
(* the rest of the root's fee f at C = 3 holds the frozen word of rung 0 *)
Theorem three_room P b c y n T : lin3e42_fast.RegA P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> y mod 4=3 -> 0<=y ->
 352*scale P<15*lin3e772_index.chargeAt P y -> 150*lin3e772_index.chargeAt P y<=3999*scale P ->
 (n,T)=fst (lin3e775_law.priceSeek P y) -> lin3xu3_num.stopAt P n T ->
 lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung (lin3e271_full.train_cost P b c) (P+(P-n)) n T) 1.
Proof.
 intros RA Ch M4 Eb Ec Y3 Y0 Lo Hi Sk (S1 & S2 & S3 & S4). pose proof (proj1 RA) as R.
 destruct (lin3e724_tok.gold P b c RA M4 Eb Ec) as (Fe & F1). unfold lin3e229_hit.hitCost in Fe.
 pose proof (lin3e722_place.good_fee P b c RA M4 Eb Ec) as (Fu & _). change (Z.to_N _) with (lin3e271_full.train_cost P b c) in Fu.
 set (f:=lin3e271_full.train_cost P b c) in *.
 pose proof (lin3e38_sz.A_big P R) as Bg. pose proof (lin3e38_sz.n_A P R) as NA. pose proof (lin3e38_sz.L_A P R) as LA.
 pose proof (lin3e38_sz.KR_R P R) as KE. pose proof (lin3e38_sz.UK_R P R) as TE. pose proof (lin3e38_lvk.OG_R P R) as OG. pose proof (proj1 R) as P0.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xu3_num.need_form P R Ch) as Nd. change (4^Z.of_nat P) with (scale P) in *.
 assert (Sw:lin3e777_child.switchBand P y) by (unfold lin3e777_child.switchBand;lia).
 destruct (lin3e775_law.priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (lin3xu3_num.back_marks P y n T w R Ch M4 Y3 Y0 Lo Sw E (conj S1 (conj S2 (conj S3 S4)))) as (_ & Cb & C4 & Cf).
 set (cost:=shortCost (P+(P-n)) n T) in *. set (bn:=Z.of_N (bnE (2*P+2))) in *. set (X:=scale P) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (Key:15*cost<=1533*(X*X)).
 { rewrite Cf. pose proof (scale_pos n) as N0. destruct (Nat.eq_dec n P) as [En|En].
   - pose proof (seek_top P (lin3e775_seed.lowStart P y) (KR P-3*y+6)) as Tp. unfold lin3e775_law.priceSeek in E. rewrite E in Tp. specialize (Tp En). subst n. fold X. unfold lin3e775_seed.lowStart in Tp. fold X in Tp.
     assert (B:X*(100*(-T))<=X*(266*X)) by (apply Z.mul_le_mono_nonneg_l;lia). replace (X*(100*(-T))) with (100*(X*(-T))) in B by ring. replace (X*(266*X)) with (266*(X*X)) in B by ring. lia.
   - assert (S5:4*scale n<=X) by (unfold X;rewrite <-scaleS;unfold scale;apply Z.pow_le_mono_r;lia). set (s:=scale n) in *.
     assert (B:s*(-T)<=s*(8*s)) by (apply Z.mul_le_mono_nonneg_l;lia). replace (s*(8*s)) with (8*(s*s)) in B by ring.
     assert (B2:(4*s)*(4*s)<=X*X) by (apply Z.mul_le_mono_nonneg;lia). replace ((4*s)*(4*s)) with (16*(s*s)) in B2 by ring. lia. }
 assert (B0:0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;[lia|exact (proj1 Eb)]). pose proof (proj1 Ec) as C0.
 pose proof (N2Z.is_nonneg (bnE (2*P+2))) as Bp. fold bn in Bp.
 assert (Fit:X<=Z.of_N f-4-cost-bn) by lia.
 assert (Rv:Z.of_N (lin3xv7_num.restRung f (P+(P-n)) n T)=Z.of_N f-4-cost) by (unfold lin3xv7_num.restRung;fold cost;apply Z2N.id;lia).
 assert (Le:(bnE (2*P+2)<=lin3xv7_num.restRung f (P+(P-n)) n T)%N) by (apply N2Z.inj_le;rewrite Rv;fold bn;lia).
 split;[exact Le|]. split.
 - apply (lin3xu3_num.rN_of _ 1%nat ltac:(lia)). rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. change (Z.of_nat 1) with 1.
   assert (Md:exists z,Z.of_nat P=4*z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). lia. }
   destruct Md as [z Md]. clear - F1 C4 Nd Md. lia.
 - rewrite (N2Z.inj_sub _ _ Le),Rv. fold bn. rewrite lin3xv7_root.p4_scale. fold X. lia.
Qed.
(* the price band of a rung for a contact in the slot marker *)
Lemma rung_low P j x : lin3e38_sz.RegSz P -> (j<P)%nat -> x mod 4=3 -> x<=AP P -> onStrip P j x -> (1<=j)%nat -> 150*lin3e772_index.chargeAt P (lowered P j x)<=3999*scale P.
Proof.
 intros R J X3 Cap On J1. destruct (lin3xv7_num.lowered_band P j x J X3 On) as (_ & _ & _ & E). set (y:=lowered P j x) in *.
 pose proof (lin3e38_sz.AP_R P R) as AE. pose proof (lin3e38_sz.L_A P R) as LA. change (4^Z.of_nat P) with (scale P) in LA. pose proof (scale_pos P) as X0.
 pose proof (lin3xu9_mark.scale_mono (S P-j) P ltac:(lia)) as M. rewrite scaleS in E. unfold lin3e772_index.chargeAt. lia.
Qed.
Local Open Scope nat_scope.
(* the reading: the rung's word, then the older word, exit on KV *)
Theorem rung_read_three k j y s : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv7_root.casB k j X) 0inf=o (den X 0inf).
Proof.
 intros P K M J J2 Cap On W Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv7_root.rung_facts k j K Odd J J2 Cap On) as Fa. fold P in Fa.
 destruct (lin3xv7_num.lowered_band P j (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
   exact (three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY W Sk St). }
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z) .
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 destruct (lin3xv7_root.rung_read 1 9 k j g 1 y s ltac:(lia) K Odd J J2 Cap On ltac:(lia) Fu Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(lia) ltac:(lia) L M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem rung_walk_three n0 z mm j : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> (contact k<=AP P)%Z -> onStrip P j (contact k) ->
 (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xv7_root.casR k j FV).
Proof.
 intros k P Kz P64 BigC M J J2 Cap On W V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv7_root.walk_bottom n0 z mm (lin3xv7_root.casB k j) FV (4*P+13) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (rung_read_three k j y s ltac:(lia) M J J2 Cap On W Y Lim Fr).
Qed.
(* the rest of the C = 3 fee is 1 mod 4: collRest (3 mod 4) never holds at the root *)
Theorem three_res f cost : (Z.of_N f mod 4=1)%Z -> (cost mod 4=0)%Z -> (0<=Z.of_N f-4-cost)%Z -> forall P,~lin3xu3_coll.collRest P (Z.to_N (Z.of_N f-4-cost)).
Proof.
 intros F C P0 P (M & _). apply (f_equal Z.of_N) in M. rewrite N2Z.inj_mod,Z2N.id in M by lia. change (Z.of_N 4) with 4%Z in M. change (Z.of_N 3) with 3%Z in M. clear - F C M. lia.
Qed.
