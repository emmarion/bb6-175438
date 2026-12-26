(* lin3ya4_miss2, by hand (stage lin3ya4): THE MISSING ROOT (AP < contact < toll) AT EITHER HEAD DIGIT, C of either parity.
   readX x mg k B f gr : the register (digit x, StepX x) in front of the root's rear B leaves it with front f and size + gr.   x = 1 is the line's reading, x = 0 the child's.
   strip_one, strip_three (ladder past AP), tape_two (two trains; older word at C = 3 mod 4), even_any (one train; 10.66 X is no longer the upper end) : the readings.
   miss_cover : NOTHING ASSUMED beyond 64 <= pK: a root law of the shared base with its reading, or missThin.
   missThin : three thin sets, in the level's own numbers only (no free variable).   No level cap; not a statement that the machine never halts. *)
From L3 Require lin3xv7_three lin3xv9_high lin3xu9_mark.
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3ya8_z_xu3_core lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_read lin3x05_guard lin3x05_one lin3xe3_root lin3xu2_root lin3xu3_back lin3xv7_num lin3xv7_read lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
From L3 Require lin3xv7_root lin3e722_place lin3e722_price lin3i24_root lin3e42_fast lin3f23_bottom.
From L3 Require lin3xv7_root lin3xv7_three lin3e695_drop lin3e695_base.
From L3 Require lin3e17_law lin3k_phi lin3e108_l1 lin3e108_end lin3e716_rear lin3e695_drop lin3e695_base lin3xv9_read lin3xv9_deep lin3xv9_high lin3exi_bottom lin3xe3_bottom lin3e111_int lin3i24_root lin3e722_place lin3e722_price lin3e723_train lin3e42_fast.
From L3 Require lin3xv9_three lin3xv9_fall lin3xv9_cover lin3xt2_even lin3xt2_root lin3e38_sz lin3e93_sweep lin3xs6_z_f27_link lin3xs6_z_i06_rear lin3e735_fee lin3e504_class lin3ya4_miss0 lin3ya4_miss1.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee LpN lin3e504_hist.due lin3xt2_walk.leanRearG lin3e716_rear.fall upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation slots := lin3e720_land.slots.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation rN := lin3e105_skel.rN.
Local Notation markFit := lin3xv7_read.markFit.
Local Notation endRes := lin3exi_bottom.endRes.
Definition digit (f:lin3f27_link.front) x := match f with lin3f27_link.F1 => 1-x | _ => x end.
Definition readX x mg k (B:list run->list run) (f:lin3f27_link.front) gr : Prop := let P:=upperP k in
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> frontX x mg P y s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) (lin3f27_link.fK f) (digit f x) (y+gr) 3 e /\ forall X,den (B X) 0inf=o (den X 0inf).
Definition missThin k : Prop := let P:=upperP k in let x:=contact k in lin3ya4_miss0.missing k /\
 ((rootDate k mod 2=1 /\ (x<=9*scale P)%Z /\ (lin3xv9_cover.thinBelow k \/ ((512*scale P<15*lin3e772_index.chargeAt P x)%Z /\ ~lin3xv9_deep.deepFall P x))) \/ lin3xv9_cover.thinToll k).
Section Kinds.
Variables (x k:nat) (mg:Z).
Local Notation P := (upperP k).
Hypothesis X01 : x<=1.
Hypothesis K : 7<=k.
Hypothesis R0 : rOK mg.
Hypothesis R1 : rOK (mg+1).
Theorem strip_one i : rootDate k mod 4=1 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) -> readX x mg k (lin3xv9_high.highB k i) F1 (2*P+6+x).
Proof.
 intros M J J2 Ps On y s Y Lim Fr. pose proof (lin3xv9_high.odd_one _ M) as Odd.
 destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _).
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
 { pose proof (lin3xv9_high.high_facts k i K Odd J J2 Ps On) as Fa. destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
   exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(lia) ltac:(lia) N ltac:(lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
 destruct (lin3xv9_high.high_read x mg k i g 3 y s X01 K Odd J J2 Ps On Rm R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*P+6+x)) with (y+2*P+6+x) by lia. exact Mg.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem strip_three i : rootDate k mod 4=3 -> k+5+S i<P -> S i<=P/2 -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) -> readX x mg k (lin3xv9_high.highB k i) FV (4*P+13).
Proof.
 intros M J J2 Ps On y s Y Lim Fr. pose proof (lin3xv9_high.odd_three _ M) as Odd.
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv9_high.high_facts k i K Odd J J2 Ps On) as Fa.
 destruct (lin3xv7_num.lowered_band P (S i) (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
 { destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
   refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(lia) ltac:(lia) ltac:(exact Nn) ltac:(lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY (lin3xv9_three.rung_low P i _ ltac:(lia) X3 On) Sk St). }
 destruct (lin3xv9_high.high_read x mg k i g 1 y s X01 K Odd J J2 Ps On Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) L M4 Ch ltac:(unfold Pnx in Y;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by lia. replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
(* two trains in a row, with the fee of an odd root *)
Definition growT := if rootDate k mod 4=?1 then 2*P+7 else 4*P+10+x.
Theorem tape_two J n g0 gs r0 : rootDate k mod 2=1 -> Forall (markFit P) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=J<=2*P -> P/2+1<=n<=P -> length (g0::gs)+J+n=2*P+2 ->
 markFit P r0 /\ rN r0=2 -> readX x mg k (fun X=>let '(_,_,a,b):=slots k (rootDate k) in trailRuns (g0::gs) (runsA J (Some r0) (runsA n a (runsB P b X)))) (lin3xv9_fall.exitF k) growT.
Proof.
 intros Odd Fit Last Kb Nb Sum (Rf & Rr) y s Y Lim Fr. pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _). pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xv7_read.half_le P) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 unfold lin3xv9_fall.exitF,growT. destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). rewrite S1.
   assert (Fe:markFit P g) by (unfold lin3xv7_read.markFit;split;[nia|exact Fu]).
   destruct (lin3ya4_miss1.two_trains x P X01 ltac:(lia) J n g0 gs r0 g mg y s Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & Pr). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
   match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end. rewrite S3.
   destruct Pr as (((Ya & Yb) & Yr) & Pb & _ & Rb).
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:markFit P g) by (unfold lin3xv7_read.markFit;rewrite (lin3xv7_root.p4_scale P) in Ya;lia).
   destruct (lin3ya4_miss1.two_trains x P X01 ltac:(lia) J n g0 gs r0 g mg y s Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word x P X01 ltac:(lia) gf (mg+1) (y+2*P+7) e Ch Pb Rb R1 ltac:(lia) WE Mg) as (o2 & l2 & f & S2 & M2 & D2).
   do 2 eexists. exists f. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run S2)|]. split.
   + replace (y+(4*P+10+x)) with (y+2*P+7+(2*P+3+x)) by lia. exact M2.
   + intro X. rewrite D,D2. reflexivity.
Qed.
Theorem read_fall : rootDate k mod 2=1 -> k+5+P/2<P -> lin3xv9_fall.fallAt k -> readX x mg k (lin3xv9_fall.fallB k) (lin3xv9_fall.exitF k) growT.
Proof.
 intros Odd J Fa y s Y Lim Fr. pose proof (lin3xv9_fall.fall_numbers k K Odd J Fa) as Nm. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). pose proof (proj1 Rg) as Big. pose proof (Nat.div_mod_eq P 4) as D4.
 pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 destruct (lin3xv9_fall.root_slot k K Odd) as (g & b & Sg). cbv zeta in Nm.
 destruct (cascadeH P (P/2-1) (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;nia).
 pose proof (lin3xu9_mark.scale_mono (P/2) P ltac:(lia)) as Hf. pose proof (scale_pos (P/2)) as H1.
 assert (Hs:p4 (P/2)=scale (P/2)) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (markFit P) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xv7_read.markFit,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xv7_read.markFit. lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xv9_read.six_fit P q ltac:(lia) ltac:(lia) ltac:(lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P/2+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:markFit P r0).
 { unfold lin3xv7_read.markFit,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (tape_two q n g0 gs r0 Odd Ld Le ltac:(lia) ltac:(lia) ltac:(lia) (conj Rf (lin3xv9_fall.mod4_two _ Rz Rm)) y s Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold lin3xv9_fall.fallB. cbv zeta. rewrite Sg. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
Theorem read_lean : rootDate k mod 2=1 -> lin3xv9_fall.leanAt k -> readX x mg k (lin3xv9_fall.leanB k) (lin3xv9_fall.exitF k) growT.
Proof.
 intros Odd La y s Y Lim Fr. destruct (lin3xv9_fall.lean_nums k K Odd La) as (_ & Cap & Kb & Dk). set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big. destruct La as (Lo & Hi).
 destruct (lin3xv9_fall.lead_fit P j (contact k) Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lin3xv9_fall.lead_rest P j (contact k) Rg Lo Hi Kb Dk) as Rs.
 assert (E:lin3exi_bottom.leadU P j (contact k)=lin3e525_tick.sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) in *. set (r0:=Z.to_N (Z.of_N (lin3e525_tick.sixGap P)-4*(tollL P-contact k)-12)) in *.
 assert (Hh:P/2+1<=P<=P) by (clear - Big;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Sum:length (lin3e525_tick.sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (tape_two j P (lin3e525_tick.sixGap P) gs r0 Odd Fit Le Kc Hh Sum Rs y s Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold lin3xv9_fall.leanB. cbv zeta. fold j. destruct (slots k (rootDate k)) as [[[m G] a] b].
 rewrite (lin3exi_bottom.rear_shape P j (contact k) a b X),E. reflexivity.
Qed.
(* ---- an even date ---- *)
Local Transparent lin3e716_rear.fall.
Lemma even_nums : rootDate k mod 2=0 -> lin3ya4_miss0.missing k -> let y:=contact k in let J:=lin3e716_rear.fall (low k) y in
 976<=P /\ (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=J<P /\ (0<=lin3e108_end.UKg J-(lin3e108_end.UKg P-y))%Z /\ (4^Z.of_nat P<=KR P)%Z /\ (799*4^Z.of_nat P<=100*y)%Z.
Proof.
 intros Ev Pr y J. pose proof (root_date k K) as F. pose proof (lin3xe3_root.big_up k K) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3ya4_miss0.missing in Pr. fold y in Pr. destruct (lin3exi_bottom.size_facts P Big) as (w & W1 & _ & W2 & _). rewrite lin3e93_sweep.p4_eq in W1.
 Local Transparent tollL. split;[unfold tollL in *;lia|]. Local Opaque tollL.
 destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K) as L12. pose proof (lin3e669_origin.bottom_age k _ K F) as Age.
 assert (Res:(y mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold y,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) y (lin3e695_base.root_lined k K) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. lia.
Qed.
Local Opaque lin3e716_rear.fall.
Definition growV := match snd (slots k (rootDate k)) with None => P+5 | Some _ => 3*P+8+x end.
Theorem even_any : rootDate k mod 2=0 -> lin3ya4_miss0.missing k -> (contact k+8*Z.of_N (LpN (P/2))<=tollL P)%Z -> readX x mg k (lin3xt2_even.leanB k) (lin3xt2_even.evenFront k) growV.
Proof.
 intros Ev Ms Hi y s Y Lim Fr. destruct (even_nums Ev Ms) as (Big & N2 & Kb & Dk & Kr & N8). set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 destruct (lin3xt2_even.slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd).
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & T1 & T2 & _).
 assert (Hl:(p4 (P/2)<=w)%Z) by (rewrite Ew;apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod_eq P 2);lia).
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 assert (Lead:Forall (markFit P) (lin3exi_bottom.leadU P j (contact k)) /\ length (lin3exi_bottom.leadU P j (contact k))=P-j+2 /\ (forall b,endRes b (lin3exi_bottom.leadU P j (contact k))=2)).
 { destruct (Z_le_gt_dec (100*contact k) (1066*4^Z.of_nat P)) as [H|H].
   - destruct (lin3xt2_read.tail_ok P j (contact k) Big N2 H Kb Dk) as (Fl & Ll & Lr).
     change (lin3exi_bottom.leadU P j (contact k)) with (lin3e525_tick.sixGap P::lin3xt2_read.tailGs P j (contact k)). split;[|split].
     + constructor;[exact (lin3xv9_read.six_fit P P ltac:(lia) ltac:(pose proof (Nat.div_mod_eq P 2);lia) (le_n _))|]. eapply Forall_impl;[|exact Fl]. intros h Hh. cbv beta in Hh. unfold lin3xv7_read.markFit. lia.
     + cbn [length]. rewrite Ll. lia.
     + intro b0. cbn [lin3exi_bottom.endRes]. apply Lr.
   - refine (lin3xv9_fall.lead_fit P j (contact k) Rg _ Hi Kb Dk). change (scale P) with (4^Z.of_nat P)%Z. pose proof (lin3e38_sz.A_big _ Rg). lia. }
 destruct Lead as (Fit & Ln & Le).
 set (r0:=Z.to_N (Z.of_N G-4*(tollL P-contact k)-12)).
 assert (Rs:markFit P r0 /\ rN r0=rN G).
 { rewrite <-(lin3e93_sweep.p4_eq P) in N2,Kr,N8. unfold lin3ya4_miss0.missing in Ms. assert (Q0:(w<=Z.of_N G-4*(tollL P-contact k)-12)%Z) by lia.
   split;[unfold lin3xv7_read.markFit,r0;lia|]. unfold r0,lin3e105_skel.rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-contact k)-12)%Z with (Z.of_N G+(-(tollL P-contact k)-3)*4)%Z by ring. apply Z_mod_plus_full. }
 destruct Rs as (Rf & Rr).
 assert (E:lin3exi_bottom.leadU P j (contact k)=lin3e525_tick.sixGap P::lin3xt2_read.tailGs P j (contact k)) by reflexivity.
 rewrite E in Fit,Ln,Le.
 destruct (lin3ya4_miss1.first_train x P X01 ltac:(lia) j _ _ r0 mg y s Fit Le ltac:(lia) ltac:(rewrite Ln;lia) Rf R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 rewrite Ln,Rr in Mg. replace (y+(P-j+2+j+3)) with (y+(P+5)) in Mg by lia.
 unfold lin3xt2_even.evenFront,growV,lin3xt2_even.leanB. cbv zeta. fold j. rewrite Es. cbn [snd].
 destruct b as [sv|];cbn [lin3xt2_read.wordOK] in Wd.
 - destruct Wd as (Rg1 & Pb & Ch & Rb). rewrite Rg1 in Mg. pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+(P+5))) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word x P X01 ltac:(lia) sv (mg+1) (y+(P+5)) e Ch Pb Rb R1 ltac:(lia) WE Mg) as (o2 & l2 & f & S2 & M2 & D2).
   do 2 eexists. exists f. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run S2)|]. split;[replace (y+(3*P+8+x)) with (y+(P+5)+(2*P+3+x)) by lia;exact M2|].
   intro X. rewrite <-D2,<-(D _). reflexivity.
 - rewrite Wd in Mg. exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). reflexivity.
Qed.
End Kinds.
(* THE COVER *)
Theorem miss_cover x mg n0 : let k:=level (S n0) in let C:=rootDate k in let P:=upperP k in x<=1 -> 7<=k -> k+5+P/2<P -> rOK mg -> rOK (mg+1) -> lin3ya4_miss0.missing k ->
 (exists B f gr,lin3ya8_z_xt2_prod.RootLawG n0 C (lin3xt2_prod.mkG (S C) (mk2 C) B f) /\ P+3<=gr<=4*P+13 /\ readX x mg k B f gr) \/ missThin k.
Proof.
 intros k C P X01 K Hr R0 R1 Ms. pose proof (lin3xe3_root.big_up k K) as B9. fold P in B9.
 destruct (Z_le_gt_dec (contact k+8*Z.of_N (LpN (P/2))) (tollL P)) as [Ht|Ht].
 2:{ right. split;[exact Ms|]. right. unfold lin3xv9_cover.thinToll. fold P. lia. }
 destruct (Nat.eq_dec (C mod 2) 1) as [Odd|Ev].
 2:{ assert (Ev0:C mod 2=0) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia). left. exists (lin3xt2_even.leanB k),(lin3xt2_even.evenFront k),(growV x k). split;[|split].
     - exact (lin3xt2_even.even_law n0 K Ev0 Ms).
     - unfold growV. fold P. destruct (snd _);lia.
     - exact (even_any x k mg X01 K R0 R1 Ev0 Ms Ht). }
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0). fold P in Rg,M4,X0.
 assert (Gt:P+3<=growT x k<=4*P+13) by (unfold growT;fold P;destruct (rootDate k mod 4=?1);lia).
 destruct (Z_le_gt_dec (contact k) (9*scale P)) as [H9|H9].
 2:{ assert (La:lin3xv9_fall.leanAt k) by (split;[fold P;pose proof (scale_pos P);lia|exact Ht]).
     left. exists (lin3xv9_fall.leanB k),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3xv9_fall.lean_law n0 _ K Odd La)|]. split;[exact Gt|exact (read_lean x k mg X01 K R0 R1 Odd La)]. }
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*scale P)) as [H|H].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*scale (P/2)) (512*scale P*scale (P/2)-40*scale P)) as [Hs|Hs].
   2:{ right. split;[exact Ms|]. left. split;[exact Odd|]. split;[exact H9|]. left. unfold lin3xv9_cover.thinBelow. fold P. lia. }
   pose proof (lin3xv9_high.past_slot k K Odd Ms H9) as Ps.
   assert (E:S (S (P/2-1))=S (P/2)) by (clear - B9;pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
   assert (Hx:exists i,i<=P/2-1 /\ onStrip P (S i) (contact k)).
   { apply lin3xv9_cover.strip_find.
     - pose proof (raise_closed 1 P ltac:(lia)) as Q1. replace (S P-1) with P in Q1 by lia. rewrite scaleS in Q1. pose proof (proj1 Ms) as Lo. fold P in Lo.
       pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
       unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
     - rewrite E. pose proof (raise_closed (S (P/2)) P ltac:(lia)) as Q1. rewrite scaleS in Q1. replace (S P-S (P/2)) with (P-P/2) in Q1 by lia.
       assert (Sc:(scale (P-P/2)*scale (P/2)=scale P)%Z) by (rewrite <-scale_add;f_equal;lia). pose proof (scale_pos (P/2)) as Q.
       apply (Z.mul_le_mono_pos_r _ _ (scale (P/2)) Q).
       assert (Q2:(15*raise P (S (P/2))*scale (P/2)=160*(scale P*scale (P/2))-40*scale P)%Z).
       { replace (15*raise P (S (P/2)))%Z with (5*(3*raise P (S (P/2))))%Z by ring. rewrite Q1. replace (5*(8*(4*scale P-scale (P-P/2)))*scale (P/2))%Z with (160*(scale P*scale (P/2))-40*(scale (P-P/2)*scale (P/2)))%Z by ring. rewrite Sc. reflexivity. }
       unfold lin3e775_seed.lowStart. lia. }
   destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by (clear - I Hr E;lia). assert (J2:S i<=P/2) by (clear - I E;lia).
   left. destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
   + exists (lin3xv9_high.highB k i),F1,(2*P+6+x). split;[exact (lin3xv9_high.high_law n0 i F1 K Odd J1 Ps On)|]. split;[lia|exact (strip_one x k mg X01 K R0 R1 i M J1 J2 Ps On)].
   + exists (lin3xv9_high.highB k i),FV,(4*P+13). split;[exact (lin3xv9_high.high_law n0 i FV K Odd J1 Ps On)|]. split;[lia|exact (strip_three x k mg X01 K R0 R1 i M J1 J2 Ps On)].
 - assert (Dc:lin3xv9_deep.deepFall P (contact k) \/ ~lin3xv9_deep.deepFall P (contact k)).
   { unfold lin3xv9_deep.deepFall. destruct (cascadeH P (P/2-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (LpN q)+6+scale (P/2)) 0) as [Y|Y];[left|right];exact Y. }
   destruct Dc as [Dy|Dn].
   + assert (Fa:lin3xv9_fall.fallAt k) by (split;[split;[exact Ms|split;[exact H9|fold P;lia]]|exact Dy]).
     left. exists (lin3xv9_fall.fallB k),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3xv9_fall.fall_law n0 _ K Odd Hr Fa)|]. split;[exact Gt|exact (read_fall x k mg X01 K R0 R1 Odd Hr Fa)].
   + right. split;[exact Ms|]. left. split;[exact Odd|]. split;[exact H9|]. right. split;[fold P;lia|exact Dn].
Qed.
(* the child's instance *)
Theorem law_of k B f gr : 7<=k -> upperP k+3<=gr<=4*upperP k+13 -> readX 0 19 k B f gr -> lin3ya4_miss0.lawF (fun U=>B (lin3e786_switch.secondOut k (rootDate k) U)) f k (4*upperP k+13).
Proof.
 intros K Gr Rd U y e Y Lim Fr. set (P:=upperP k) in *.
 destruct (Rd y e ltac:(fold P;lia) ltac:(fold P;lia) (or_introl Fr)) as (o & l & e' & Run & Mg & D). fold P in Mg.
 exists o,l,e',(y+gr). split;[exact Run|]. split;[|split;[lia|exact (D _)]].
 unfold lin3xs6_z_f27_link.frontAt. replace (lin3f27_link.fH f) with (digit f 0) by (destruct f;reflexivity).
 exact (lin3xs6_z_i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
Qed.
