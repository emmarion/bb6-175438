(* lin3yb7_w_yb1_edge5 (stage lin3yb1): THE ROOT C = 4m+15 WITH 15 A <= 352 X STEPS BEHIND ANY EXIT OF THE LINE, or a row gap is named.
   edge_part : edgeRootAt from the level's own date and price.   edge_restG : one step, any exit, bumped rows asked five visits later (that pays the slack of the foot).
   edge_step : lin3yb7_w_yb1_line6.rootStep edge3, edge3 k : rootT k = 3, not rootPays, 15 A <= 352 X (A = 12P+16+4 rootX).   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e38_lvl lin3e105_skel lin3e93_sweep lin3e257_measured lin3e257_budget lin3e259_index lin3e573_order lin3e570_row lin3e584_row lin3e714_train lin3e716_iter lin3e725_tag lin3e729_slots lin3e772_index lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h15_e505_pay lin3h17_e546_gate lin3h22_values lin3h70_root lin3e669_align lin3h92_meter lin3e41_fin lin3i38_root lin3i42_link lin3i48_shape lin3i49_form lin3ex6_open lin3v20_mid lin3x03_mid lin3x03_root lin3x08_ready lin3x10_root lin3xb7_link lin3xs6_z_xb7_link lin3xf3_root lin3xf3_num lin3xg2_call lin3x32_frame lin3ya0_free lin3ya7_exit lin3ya7_step lin3ya7_rest lin3ya7_roots lin3yb1_own lin3yb1_root lin3yb1_low lin3yb1_mread lin3yb1_mlaw lin3yb1_mroot lin3yb1_rows2 lin3yb1_line2 lin3yb7_w_yb1_line6 lin3yb1_edge1 lin3yb1_edge2 lin3yb1_edge3 lin3yb1_edge4 lin3yb1_line.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation bump := lin3i38_root.bump.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation slack := lin3yb1_mlaw.slack.
Local Notation xE N m := (@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))).
Definition edgeR (N m:nat) : Prop := lin3yb1_edge1.edgeRootAt N m /\ (0<=xE N m)%Z.
Theorem edge_part N m : 7<=level N -> rootC (level N)=4*m+15 -> S (rootC (level N))<lastTurnL (level N) ->
 (15*lin3e772_index.chargeAt (upn N) (rootX (level N))<=352*4^Z.of_nat (upn N))%Z -> edgeR N m.
Proof.
 intros K EC Late Hi. set (k:=level N) in *. pose proof (lin3yb1_own.own_over k K) as F. assert (Ec:rootC k=lin3x03_mid.cutDate m 3) by (unfold lin3x03_mid.cutDate;lia).
 unfold lin3yb1_root.rootX in Hi. rewrite Ec in *. assert (Odd:lin3x03_mid.cutDate m 3 mod 2=1) by (replace (lin3x03_mid.cutDate m 3) with (1+(2*m+7)*2) by (unfold lin3x03_mid.cutDate;lia);rewrite Nat.Div0.mod_add;reflexivity).
 pose proof (lin3yb1_low.merge_all k (lin3x03_mid.cutDate m 3)) as Pr. cbv zeta in Pr. specialize (Pr K F Odd Hi).
 pose proof (lin3xf3_root.third_price N m K) as Px. rewrite (lin3xf3_num.Dt m) in Px. fold k in Px.
 destruct (lin3xf3_root.third_mark m) as [Mk _]. rewrite (lin3xf3_num.Dt m) in Mk. rewrite Mk,Px in Hi.
 assert (X0:(0<=xE N m)%Z).
 { fold k. rewrite <-Px. destruct (lin3h70_root.bottom_readyL true k K) as (Vi & _).
   refine (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 Vi))))) (lin3e669_align.floor_value _ _ (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2))) Vi _)). unfold lin3x03_mid.cutDate. clear. lia. }
 split;[|exact X0]. destruct F as (Lim & Over). split;[exact Lim|]. split;[exact Over|]. split;[exact Pr|]. split;[|exact Late].
 fold k. unfold lin3e772_index.chargeAt in Hi. exact Hi.
Qed.
Theorem edge_restG z m L fr qe (src dst0:Q*tape) : let N:=S (S (S (S z))) in let C:=lin3x03_mid.cutDate m 3 in
 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> level N<=16*m+43 -> 2*(8*level N+64)<=C -> S C<=L -> S L<=2*upn N -> (valueAt (d0 N) (r0 N) L 0<=lin3e9_unit.AP (upn N))%Z ->
 edgeR N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> lin3ya7_exit.lineExit N (S L) fr qe -> fr<>FV ->
 lin3yb1_rows2.rowsBumpedG N m (S C) (5+L) ->
 (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (S C) (S L)<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (S C) (S L) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (S C) (S L))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (S (S (S z))) z dst0 -> exists dst,src -[tm]->+ dst /\ lin3ya0_free.entryF N (S (S z)) dst.
Proof.
 intros N C Z1 K9 K41 Lf HD Big Late Q2 Zero (Th & X0) Room Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Ag & Sh & Len & Gr & Lk) Win Start Run En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (Ek:level (S (S (S z)))=z+7) by (unfold level;clear;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia). assert (K7:7<=level N) by (clear - K9;lia).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level N) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H. pose proof (Nat.div_mod k 4 ltac:(discriminate)). pose proof (Nat.div_mod (S k) 4 ltac:(discriminate)). pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)). lia. }
 pose proof Th as (Lim & Over & Price & Wd & LateC). pose proof Price as (Odd & _ & Cap).
 pose proof (lin3yb1_edge1.edge_root_ready N m K7 Th) as Rd. fold C in Rd,LateC,Lim,Over,Price,Odd,Cap.
 pose proof (lin3yb1_edge1.edge_refusal N m (bump ws) K7 HD Th Room Ag) as Rp. fold C in Rp.
 assert (Big1:2*(8*level N+64)<=S C) by (clear - Big;lia).
 assert (Mk:markerAt 2 C=2*m+8 /\ markerAt 2 (S C)=2*m+8 /\ S C/2=2*m+8).
 { unfold C,lin3x03_mid.cutDate,lin3e259_index.markerAt. split;[|split];symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)];clear;lia. }
 destruct Mk as (Mk & Mk1 & Hf).
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3e105_skel.rN (lin3yb1_edge2.edgeGap N m)=3 /\ (lin3e93_sweep.p4 (upn N)<=Z.of_N (lin3yb1_edge2.edgeGap N m)<=64*lin3e93_sweep.p4 (Pnx (upn N)))%Z).
 { apply (lin3yb1_edge2.edge_slot N m K7);rewrite EC;[exact Lim|exact X0|exact Wd]. }
 assert (Pb:512<=upn N) by (pose proof (proj1 (lin3e38_lvl.regPL (level N) 1 ltac:(clear - K7;lia))) as B;change (lin3e38_lvl.PL (level N) 1) with (upn N) in B;revert B;generalize (upn N);clear;intros;lia).
 pose proof (lin3yb1_edge2.edge_read (upn N) _ Pb (proj1 Sl) (proj2 Sl)) as Rdg.
 pose proof (lin3yb1_mlaw.foot_read N (S C) (2*m+8) _ FE 1 ltac:(rewrite Hf;apply le_n) Rdg ltac:(clear;lia)) as Foot.
 assert (Tags:lin3e725_tag.pricesFit (d0 N) (r0 N) (S C) (2*m+8)).
 { apply (lin3ya7_roots.tags_first N C (2*m+8) K7);[unfold C,lin3x03_mid.cutDate;clear;lia|]. intros j J. destruct (lin3h70_root.bottom_readyL true (level N) K7) as [V _]. rewrite Mk in Cap.
   refine (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 N) (r0 N) C j C (2*m+8) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) _) Cap);unfold C,lin3x03_mid.cutDate;clear - J;lia. }
 assert (RR:lin3ya7_exit.readyAt N (S C) (2*m+8)) by (rewrite <-Mk1;exact Rd).
 pose proof (lin3yb1_mlaw.grow_later N (S C) (2*m+8) L RR Late Q2) as G5.
 set (dum:=((d0 N,r0 N,0,0,(0,0%N,None,None)):lin3f27_fold.rowD)).
 assert (Ed:rowsGrow (dum::all)=3*upn N+10+rowsGrow all).
 { unfold dum. cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow. rewrite Nat.sub_0_r. cbn [lin3e716_iter.savedCount]. change (dP (d0 N)) with (upn N). change (0/2) with 0. clear. lia. }
 change (N-2) with (S (S z)) in Gr. pose proof (Win (dum::all) ltac:(rewrite Ed;clear - Gr G5;lia)) as W. rewrite Ed in W.
 assert (Wn:lin3ya7_step.winOK N (S z) (S C) (S L) qe (rowsGrow all+(rowGrow (d0 N) (r0 N) (S C) (S L)+slack N))) by (unfold lin3ya7_step.winOK,lin3yb1_mlaw.slack in *;cbv zeta in *;clear - W;lia).
 assert (SW:lin3yb1_edge3.sweepV N (S C) (lin3xf3_root.thirdRow N m) (S z) (lin3v20_mid.midRows lt qs (bump ws))).
 { refine (lin3yb1_edge3.edge_sweep N (S z) (S C) (lin3xf3_root.thirdRow N m) (2*m+8) (fun X=>trailRuns [lin3yb1_edge2.edgeGap N m] X) (FE,3) L fr qe _ EN Big1 Late Zero (eq_sym Mk1) (fun X=>eq_refl) RR ltac:(rewrite Hf;clear;lia) Tags Foot Ex Nf _).
   intros wz M. rewrite (Sh wz M). split;[exact Len|]. split;[exact Wn|]. exists 3. destruct Wn as (Fl & _ & _ & Hc). cbv zeta in Fl. apply Lk.
   - rewrite Len. pose proof (lin3i48_shape.scale_top (level N) (S z)) as St. change (3+S z) with N in St. rewrite St.
     assert (EZ:Z.of_nat N=(4+Z.of_nat z)%Z) by (unfold N;clear;lia). assert (EZ2:Z.of_nat (S z)=(1+Z.of_nat z)%Z) by (clear;lia). rewrite EZ. rewrite EZ2 in Fl.
     revert Fl. change (dP (lin3e584_row.profile (level N) (S (S z)))) with (topT N (S z)). generalize (topT N (S z)) qe. clear. intros. lia.
   - pose proof (lin3i49_form.limit_mono (upn N) (Pnx (upn N)) ltac:(clear;unfold Pnx;generalize (upn N);intro;lia)) as Lm. revert Hc Lm.
     generalize qe (limit (upn N)) (limit (Pnx (upn N))) (rowsGrow all) (rowGrow (d0 N) (r0 N) (S C) (S L)) (slack N). clear. intros. lia. }
 exact (lin3yb1_edge4.edge_pair lowa lowb (S (S z)) z hh rc cb m (S C) (lin3xf3_root.thirdRow N m) 80 lc lt qs hc P g ws src dst0 Ek K4 Z1 (Z.le_refl _) Hand (conj K9 (le_n _)) I I Lf Orb Rp SW Start Run Out).
Qed.
Definition edge3 (k:nat) : Prop := rootT k=3 /\ ~lin3yb1_root.rootPays k /\ (15*lin3e772_index.chargeAt (upperP k) (rootX k)<=352*4^Z.of_nat (upperP k))%Z.
Theorem edge_step : lin3yb7_w_yb1_line6.rootStep edge3.
Proof.
 intros N z QE fr qe K9 K41 EN Z1 Kz Hq Zq Ex Nf Win (T3 & Np & L3). set (k:=level N) in *. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. pose proof (lin3yb1_own.own_band N _ Kz K9) as (_ & _ & _ & B4 & B5 & _). fold k in Er,Bg,Ec,B4,B5.
 assert (Q2:S QE<=2*upperP k). { assert (Pu:upperP k=8*P0K k+16) by (unfold upperP,Pnx,PK;clear;lia). rewrite Pu. revert B4 B5 Hq. generalize (4^(5+S z)) (P0K k) (lastTurnL k). clear. intros. lia. }
 assert (EC:rootC k=4*rootM k+15) by lia. assert (X15:(rootX k<=15*4^Z.of_nat (upperP k))%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));unfold lin3e772_index.chargeAt in L3;lia).
 destruct (lin3yb7_w_yb1_line6.bumped5 N K9 K41 (5+QE) ltac:(fold k;lia) EC X15) as [R|G];[left|right;exact G]. fold k in R.
 assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
 rewrite Es in R,Win. assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;lia).
 assert (Rt:edgeR N (rootM k)) by exact (edge_part N (rootM k) K7 EC ltac:(fold k;lia) L3).
 pose proof (lin3yb1_own.own_open N K9) as Lf. pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD. fold k in HD,Lf.
 assert (Rm:forall q,q<lin3x03_mid.cutDate (rootM k) 3 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);fold k;lia).
 assert (Bg2:2*(8*k+64)<=lin3x03_mid.cutDate (rootM k) 3) by (rewrite Cv;exact Bg). assert (Lt:S (lin3x03_mid.cutDate (rootM k) 3)<=QE) by (rewrite Cv;lia).
 intros src dst0 Start Run En. change (lin3x32_frame.lineEntry (N-1) (N-4) dst0) in En.
 revert Rm Bg2 Lt Rt R Win. generalize (rootM k) HD. intros m0 HD0 Rm Bg2 Lt Rt R Win.
 unfold k in *. clear k Er Bg Ec B4 B5 EC X15 Es Cv T3 Np L3 HD. subst N. replace (S (S (S (S z)))-4) with z in En by (clear;lia). change (S (S (S (S z)))-1) with (S (S (S z))) in En.
 exact (edge_restG z m0 QE fr qe src dst0 Z1 K9 K41 Lf HD0 Bg2 Lt Q2 Zq Rt Rm Ex Nf R Win Start Run En).
Qed.
