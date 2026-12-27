(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e232_to_e493_land e246_to_i25_sizes e259_to_i38_budget e27_to_e28_merge e27_to_e38_up e30_to_e40_chk e343_to_e695_law
 e38_to_e579_speed e39_to_w08_pow e437_to_e566_core e445_to_i49_final e448_to_f23_slots e477_to_f03_head e491_to_e706_join e522_to_e566_weight
 e549_to_i12_two e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent
 e697_to_h22_four e713_to_e722_cap e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot
 e741_to_v11_wordall e74_to_e196_spill e83_to_e89_tokj exv_to_exv_rows exv_to_xy0_read f17_to_h93_rows f56_to_xe5_cut i03_to_v13_slot
 i03_to_zf0_contact i12_to_w12_guards m1_to_m2_reent v06_to_v06_dates v18_to_xf4_cut w12_to_w14_rootg w14_to_xf5_mark w27_to_xt0_tall w41_to_xt7_root
 xs7_to_xw4_visit.
From L3 Require lin3xf5_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.

Module lin3xi2_link.
(* One row whose marker 0 is gone at its last visit: the guard it needs (rowGuardN), its walk (row_linkN) and the link into a list of rows (link_gone). *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3e9_unit.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition rowGuardN mg d r u m1 (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m1-u in let h:=u/2 in let z:=savedCount d r u h t in let x:=valueAt d r m1 0 in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ u<m1 /\ lin3h97_row.rowOK d r u /\
 lin3h97_scan.guardsW d r u h t /\ pricesFit d r m1 z /\ 1<z /\
 wideMarker d r m1=0 /\ (AP P<x)%Z /\ lin3e716_turn.digitOK d r m1 /\ ((tollL P<=x)%Z -> forall y,y<=limit P -> endBounds P y (Z.to_N (x-tollL P))) /\
 snd f=3 /\ fst f<>FV /\ botOKG2 P (FE,3) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u (S m1)+3<=limit P.
Theorem row_linkN mg d r u m1 v f lo hi q s :
 let P:=dP d in
 rowGuardN mg d r u m1 v f lo hi -> lo<=q<=hi -> stateG mg P f q s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG2 (FE,3) v) q' e /\
  q<=q'+2 /\ q'<=q+rowGrow d r u (S m1) /\ q+(S m1-u)*(P+3)<=q'+2 /\
  forall T,den (rowRuns d r u (S m1) v T) 0inf=obj (den T 0inf).
Proof.
 intros P G Q H. assert (U0:u<m1) by exact (proj1 (proj2 (proj2 (proj2 G)))).
 unfold rowGuardN,rowGrow,rowRuns,afterPasses in *. cbv zeta in G. fold P in G|-*.
 assert (E1:S m1-u=S (m1-u)) by (clear - U0;lia). rewrite E1 in G|-*. clear E1.
 remember (m1-u) as t eqn:Et. assert (Eu:u+t=m1) by (clear - U0 Et;lia).
 remember (savedCount d r u (u/2) t) as z eqn:Ez.
 destruct G as (R0 & R0' & L & U & Ok & Gd & Pf & Z0 & W0 & Cost & Dg & Eb & Fb & Nf & Bg & Lo & Hi).
 assert (S0:savedCount d r u (u/2) (S t)=0) by (cbn [savedCount];rewrite Eu;exact W0).
 rewrite S0 in Hi|-*.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 pose proof (lin3h97_scan.savedW_le d r u (u/2) t Gd) as Sv. rewrite <-Ez in Sv.
 destruct f as [fr b]. cbn [fst snd] in Fb,Nf. subst b.
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M0:funding mg fb P q 3 s).
 { unfold fb,stateG in *. cbn [fst snd] in H. destruct fr;[exact H|exact H|congruence]. }
 assert (Q64:64<=q) by (unfold Pnx in Lo;lia).
 rewrite Nat.mul_succ_l in Hi|-*.
 pose proof Ok as (_ & Lu & _ & Mid0 & Lean0).
 destruct (lin3xf5_scan.gone_zero d r u mg fb m1 z q 3 s R1 L Lu Mid0 Lean0 ltac:(clear - U0;lia) W0 Z0 Pf Dg Q64 ltac:(fold P;(clear - Et Hi L P Q Sv U0; lia)) Cost (fun Tl=>Eb Tl (q+P+1) ltac:(fold P;lia)) M0)
  as (o1 & l1 & e1 & Run1 & M1 & D1). fold P in M1.
 destruct (lin3i03_scan.rewind_c d r u Ok mg u (u/2) t R1 (le_n u) Gd false (q+P+3+z) e1 ltac:((clear - L P Q64 U0 Z0; lia))
   ltac:(fold P;rewrite <-Ez;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ez in Sz.
 assert (M2':stateG mg P (FE,3) y e2) by (destruct t;exact M2).
 destruct (bottom_linkG2 mg P (FE,3) v y e2 R0 R0' L Bg ltac:(destruct t;(first [clear - Et L Lo P Q Sv Sz U0 Z0; lia | clear - L Lo P Q Sv Sz U0 Z0; lia | clear - Et L Lo P Q Sz U0; lia | lia])) ltac:(destruct t;(clear - Hi P Q Sz U0; lia)) M2')
   as (o & l & e & q' & Run & M & B1 & B2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 (StepM_trans _ _ _ _ _ _ _ Run2 Run))|].
 split;[exact M|]. split;[destruct t;(first [clear - B1 Et L P Sv Sz U0 Z0; lia | clear - B1 L P Sv Sz U0 Z0; lia | clear - B1 Et L P Sz U0; lia | lia])|]. split;[destruct t;(clear - B2 P Sz U0; lia)|]. split;[destruct t;(first [clear - B1 P Sv Sz U0 Z0; lia | clear - B1 P Sz U0; lia | lia])|].
 intro T. change (passGaps d r (S m1) 0) with (@nil N). cbn [trailRuns rearAfter]. rewrite Eu,<-Ez,D1,D2,D. reflexivity.
Qed.
Theorem link_gone mg d r u m1 v f fl lo hi ws :
 rowGuardN mg d r u m1 v f (lo+2*length ws) hi ->
 lin3xb7_link.linkOK (mg+1) (Pnx (dP d)) (botG2 (FE,3) v) fl lo (hi+rowGrow d r u (S m1)) ws ->
 lin3xb7_link.linkOK mg (dP d) f fl lo hi ((d,r,u,S m1,v)::ws).
Proof.
 intros G Rest q s Q H. cbn [length] in Q.
 destruct (row_linkN mg d r u m1 v f _ hi q s G ltac:(lia) H) as (o1 & l1 & e1 & q1 & Run1 & M1 & W1 & W1' & V1 & D1).
 destruct (Rest q1 e1 ltac:(lia) M1) as (o2 & l2 & e2 & q2 & Run2 & M2 & W2 & W2' & V2 & D2).
 exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,q2. cbn [length liftP rowsGrow rowsRuns rowsLowG].
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[replace (mg+Z.of_nat (S (length ws)))%Z with (mg+1+Z.of_nat (length ws))%Z by lia;exact M2|].
 split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D1,D2. reflexivity.
Qed.
End lin3xi2_link.

Module lin3ya2_lean.
(* The lean facts of a row (clearOK, paidOK, midOK, leanOK, ready) at every index j+4 <= k that lin3xu0_row's theorems allow, with no premise on the
   date.
   The rows of the machine have j+5 <= k; the row theorems (lin3xu0_walk, lin3xu0_state, lin3xv6_link) are stated for j = k-4 too. There four dates are
   enough: lin3xw7_clock.lean_fast with s = 4, because 8k+64+8(k-3) <= 8 * 2^(k-3) * 4. *)
Lemma edge_pow6 m : 16*(m+6)+40<=32*2^(m+3).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+3) with (S (m+3)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_lean k j u : 6<=k -> j+4<=k -> 8<=u -> rU k j<=u ->
 lin3f56_lean.clearOK (rD k j) (rR k j) u /\ lin3f27_link.paidOK (rD k j) (rR k j) u /\ lin3f27_link.midOK (rD k j) (rR k j) u /\ lin3f27_link.leanOK (rD k j) (rR k j) u.
Proof.
 intros K J U8 U. destruct (Nat.le_gt_cases (j+5) k) as [J5|J5];[exact (lin3xw7_ready.row_lean6 k j u ltac:(lia) J5 U)|].
 assert (E:8*k+64+8*S j<=8*2^S j*4).
 { pose proof (edge_pow6 (k-6)) as L. replace (k-6+6) with k in L by lia. replace (k-6+3) with (S j) in L by lia. lia. }
 exact (lin3xw7_clock.lean_fast (rD k j) (rR k j) k (S j) u 4 K ltac:(lia) (lin3xu0_row.row_size k j K J)
   (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_plain k j K J) (lin3xu0_row.row_rapid k j K J) E ltac:(lia) ltac:(lia)).
Qed.
Theorem row_clear k j u : 6<=k -> j+4<=k -> 8<=u -> rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J U8 U. exact (proj1 (row_lean k j u K J U8 U)). Qed.
Theorem row_ready k j : 6<=k -> j+4<=k -> 9<=rU k j -> rU k j<rM k j -> lin3xe2_row.ready (rD k j) (rR k j) (rU k j) (S j).
Proof.
 intros K J U8 L. unfold lin3xe2_row.ready.
 split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact (lin3xu0_row.row_money k j K)|].
 split;[exact (lin3xu0_row.row_lam k j K J)|]. split;[exact (lin3xu0_row.row_rapid k j K J)|]. split;[exact (lin3xu0_row.row_lined k j K J)|].
 split;[exact (lin3xu0_row.row_marked k j K J L)|]. split;[exact (lin3xu0_row.row_digit k j K J)|].
 split;[lia|]. split;[exact (lin3xu0_row.row_fund k j K J)|exact (row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia))].
Qed.
(* Row two: twice the bound 16k+80 is below its date, because 52 * 4^(k-5) >= 32k+163. *)
Lemma zero_pow m : 32*(m+7)+163<=52*4^(m+2).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+2) with (S (m+2)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_zero_big k : 7<=k -> 2*(16*k+80)<=rU k 0.
Proof.
 intro K. pose proof (zero_pow (k-7)) as L. replace (k-7+7) with k in L by lia. replace (k-7+2) with (k-5-0) in L by lia.
 exact (lin3xw7_ready.bound_auto k (k-7) 0 ltac:(lia) ltac:(lia) L).
Qed.
(* row three: from k = 8 on by the floor; at k = 7 its date, when it is not the deadline, is 207, 3 mod 4, so it is never Spent *)
(* an untied row's date from its two tests, without its deadline *)
Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e570_row lin3w11_rows
 lin3w11_tests lin3w12_level lin3w48_fast lin3w48_pow lin3w11_mass.
Lemma untied_date k j h : 6<=k -> j+4<=k -> rU k j<rM k j -> safeN k j h -> lin3w18_two.over3N k j (S h) (S h/2) -> rU k j=S h.
Proof.
 intros K J L S0 T2. pose proof (lin3xu0_row.row_is k j K J) as R.
 pose proof (lin3w18_two.row_over3 k j _ _ (S h) (S h/2) K R (half_le (S h)) T2) as Ov. change (lin3e573_order.valueAt (rD k j) (rR k j) (S h) (S h/2)) with (rowPrice (rD k j) (rR k j) (S h)) in Ov.
 destruct (lin3xu0_row.date_stop k j K) as (_ & [E|D] & _);[lia|].
 assert (G:h<rU k j). { destruct (Nat.lt_ge_cases h (rU k j)) as [H|H];[exact H|]. pose proof (lin3xu0_row.row_safe k j h K J S0 (rU k j) H). lia. }
 exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j _ K J Ov)).
Qed.
Lemma seven_three k : k=7 -> rU k 1<rM k 1 -> rU k 1 mod 4=3.
Proof.
 intros E7 L. assert (K:6<=k) by lia. assert (J:1+4<=k) by lia.
 assert (T1:safeE (direct k (pK k) 1) 206 (pK k)=true) by (rewrite E7;vm_compute;reflexivity).
 assert (T2:over3E (direct k (pK k) 1) 207 103 (pK k)=true) by (rewrite E7;vm_compute;reflexivity).
 rewrite safe_e in T1. rewrite over3_e in T2. clear E7.
 assert (H:exists h,Z.of_nat h=206%Z /\ Z.of_nat (S h)=207%Z /\ Z.of_nat (S h/2)=103%Z /\ S h mod 4=3) by (exists 206;vm_compute;auto). destruct H as (h & H1 & H2 & H3 & H4).
 rewrite (untied_date k 1 h K J L (safe_test k 1 h _ (pK k) K eq_refl H1 T1) (lin3w18_two.over3_test k 1 (S h) (S h/2) _ _ (pK k) K eq_refl H2 H3 (half_le (S h)) T2)). exact H4.
Qed.
Lemma one_pow m : 32*(m+8)+163<=52*4^(m+2).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+2) with (S (m+2)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem row_three_big k : 6<=k -> rU k 1<rM k 1 -> rU k 1 mod 4=2 -> 2*(8*k+64)<=rU k 1.
Proof.
 intros K L M. destruct (Nat.eq_dec k 6) as [E6|N6].
 { exfalso. assert (RM:rM k 1=(lin3e653_start.horizonX k-9)/4) by reflexivity. rewrite RM in L. clear RM. rewrite E6 in L,M. pose proof lin3xw3_low.six_one as F1. pose proof (lin3e653_start.six_limit _ (lin3e653_start.computed_second 6 (le_n _))) as F0.
   assert (H:(lin3e653_start.horizonX 6-9)/4<=50) by (pose proof (Nat.div_mod_eq (lin3e653_start.horizonX 6-9) 4);lia). revert L M F1 H. generalize (rU 6 1) ((lin3e653_start.horizonX 6-9)/4). intros a b L M F1 H. assert (E9:a=49) by lia. subst a. discriminate M. }
 destruct (Nat.eq_dec k 7) as [E|N]. { rewrite (seven_three k E L) in M. discriminate M. }
 pose proof (one_pow (k-8)) as P. replace (k-8+8) with k in P by (clear -K N N6;lia). replace (k-8+2) with (k-5-1) in P by (clear -K N N6;lia).
 pose proof (lin3xw7_ready.bound_auto k (k-7) 1 ltac:(clear -K N6;lia) ltac:(clear -K N6;lia) P) as G. clear -G K. lia.
Qed.
End lin3ya2_lean.

Module lin3xu0_walk.
(* How the register walks one row, for every row j of level k (j = 0 row two, 1 row three, 2+z the row profile k z) and every deadline m.
   cut_row the price at the date pays the toll, marker 0 is left at the last date before m, two markers to spare
   tall_row the same without the two markers
   tie_row the date is the deadline
   odd_row unpaid at an odd date (lin3xe2_row.low_free)
   spent_row unpaid at a date 2 mod 4, slot paidFields -> F1
   bare_row unpaid at a date 0 mod 4, slot one bare gap -> FE
   gone_row paid, marker 0 gone at the last date before the deadline (the row after a bare one, deadline raised by one) *)
Import List lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX
 p4 lin3e111_marg.BQ.
Local Notation toll d := (lin3e227_upper.tollL (dP d)).
(* The numbers of a row unpaid at an even date x. *)
Definition evenRow d r x m : Prop :=
 x mod 2=0 /\ S x<m /\ 12<=x /\ (rowPrice d r x<=AP (dP d))%Z /\ (rowPrice d r x<toll d)%Z /\
 (toll d<=rowPrice d r (S x))%Z /\ wideMarker d r (S x)+2<=S x/2 /\ 0<wideMarker d r (m-1).
Section Row.
Variables (k j m:nat).
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Hypothesis Lr : x<rM k j.
Lemma lam2 : (2<=dlam d)%Z. Proof. rewrite (lin3xu0_row.row_lam k j K J). apply lin3e40_w4.lamT_ge. Qed.
Lemma early : forall i,1<=i<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r i).
Proof. intros i I. exact (lin3i12_fee.basic_early _ _ _ _ _ i (lin3xu0_row.row_basic k j K J) I). Qed.
Section Even.
Hypothesis E : evenRow d r x m.
Hypothesis Cl : lin3f56_lean.clearOK d r (S x).
Lemma half_same : S x/2=x/2.
Proof. exact (lin3xd7_spent.half_evenS x (proj1 E)). Qed.
Theorem even_form : lin3h97_row.rowOK d r (S x) /\ lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x) /\
 lin3e725_tag.pricesFit d r m (lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) /\
 lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1).
Proof.
 destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 destruct (lin3xu0_row.row_ready k j K J Lr) as (V & Li & Rp & Du & Line & Mk).
 pose proof half_same as Half. pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros v i Hv Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros v i Hv Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi.
 pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (Hf:S x/2<=S x) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (Mf:forall a,a<m-S x -> 0<wideMarker d r (S x+a) /\ wideMarker d r (S x+a)+2<=lin3e716_iter.savedCount d r (S x) (S x/2) a).
 { refine (lin3f58_keep.markers_from_last d r (S x) (m-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _).
   intros _. replace (S x+(m-S x)-1) with (m-1) by lia. exact Last. }
 assert (Gd:lin3h97_scan.guardsW d r (S x) (S x/2) (m-S x)).
 { intros a A. cbv zeta. destruct (Mf a A) as (M0 & M2). split;[exact M0|].
   split;[exact (lin3e716_iter.keep_later d r (S x) (S x/2) (S j) V Li Rp Du1 Hf Fi Fo Mk1 a)|]. split;[|left;exact M2].
   destruct a as [|a];cbn [lin3e716_iter.savedCount].
   - rewrite Nat.add_0_r. rewrite Half. apply lin3e725_tag.tags_before;[exact Pl|pose proof (Nat.Div0.mul_div_le x 2);lia|].
     intros a0 Hj.
     refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (lin3e573_order.valueAt d r x (x/2)).
     assert (Hx2:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
     exact (lin3e573_order.mark_order d r x a0 x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx2 (le_n _) ltac:(lia)).
   - replace (S x+S a) with (S (S x+a)) by lia. exact (lin3e725_tag.emitted_tags d r (S x+a) Pl). }
 assert (Sv:lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)=wideMarker d r (m-1)).
 { destruct (m-S x) as [|t] eqn:Et;[lia|]. cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 assert (L:128<=dP d) by lia.
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|]. split;[exact Gd|]. split;[|exact Sv]. rewrite Sv.
 pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. exact Tg.
Qed.
Theorem spent_slot : x mod 4=2 -> lin3i42_link.botOKG (dP d) (FE,3) (lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Proof.
 intro M4. destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 set (P:=dP d).
 assert (R:RegA P) by exact (lin3xu0_row.row_reg k j K J).
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (h:=thirdLength x).
 assert (Y:x=S (thirdDate h)).
 { unfold h,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(clear;lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 change (rowPrice d r x<lin3e227_upper.tollL P)%Z in Tl.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by (clear - P Te Tl Y0;lia).
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 pose proof early as Pay. change (dP d) with P in Pay.
 assert (H4:thirdDate h=localDate h+4) by (unfold thirdDate,localDate;(clear - h;lia)).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate h)) ltac:(clear - H4 Y h;lia)) (Pay (S (S (localDate h))) ltac:(clear - H4 Y h;lia)) (Pay (localDate h+3) ltac:(clear - H4 Y h;lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate h) (rowGap d r h)) /\ residueB P (savedAt d r (thirdDate h) (rowGap d r h))=3).
 { rewrite <-(kept_gap d r h lam2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by (clear;lia).
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate h) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(clear - P;lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate h) (rowGap d r h)).
 { unfold slotFee. cbv zeta. fold h P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(clear;lia) ltac:(clear - L128 P;lia));(clear - H P;lia)).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by nia.
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by (clear - P;lia). assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by (clear - N3;lia).
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;(clear - N3;lia)).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
Theorem even_free v f mg fr : lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> freeAt mg (d,r,S x,m,v) (fr,3) f.
Proof.
 intros Bg Fb R0 R1. destruct even_form as (Rk & Gd & Pf & Sv). destruct E as (_ & Jm & _ & _ & _ & _ & _ & Last).
 assert (Pos:0<lin3e716_iter.savedCount d r (S x) (S x/2) (m-S x)) by (rewrite Sv;exact Last).
 exact (lin3w03_size.cut_gen mg _ _ _ m _ fr _ Jm Bg Fb
   (fun lo hi Lo Hi=>proj1 (lin3i49_form.guard_form mg _ _ _ m _ fr lo hi R0 R1 Jm Rk Gd Pf Pos Bg Lo Hi))).
Qed.
Theorem spent_row mg fr : x mod 4=2 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 freeAt mg (d,r,S x,m,lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)) (fr,3) (F1,3).
Proof. intros M4 R0 R1. exact (even_free _ _ mg fr (spent_slot M4) eq_refl R0 R1). Qed.
Definition bareSlot : lin3e257_budget.fields := lin3f34_rows.extraFields (dP d) (rowPrice d r x) (feeAt d r (thirdDate (thirdLength x))).
Theorem bare_slot : x mod 4=0 -> (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z -> lin3i42_link.botOKG (dP d) (FE,3) bareSlot.
Proof.
 intros M4 C5. destruct E as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_reg k j K J) as R. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xi2_spent.date40 x M4 ltac:(lia)) as Y. set (t:=thirdDate (thirdLength x)) in *.
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 pose proof early as Pay.
 unfold bareSlot,lin3f34_rows.extraFields. cbv zeta. fold t. cbn [lin3i42_link.botOKG]. split;[|exact Logic.I].
 unfold lin3e768_pass.backGap. change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia. apply lin3x93_wide.rich_taggedW.
 exact (lin3x93_wide.wide_bandW (dP d) _ _ _ R D4 (Pay (S t) ltac:(lia)) (Pay (S (S t)) ltac:(lia)) (conj Y0 (conj C5 Ym))).
Qed.
Theorem bare_row mg fr : x mod 4=0 -> (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 freeAt mg (d,r,S x,m,bareSlot) (fr,3) (FE,3).
Proof. intros M4 C5 R0 R1. exact (even_free _ _ mg fr (bare_slot M4 C5) eq_refl R0 R1). Qed.
End Even.
(* Paid rows, any deadline m above the date *)
Section Paid.
Hypothesis Um : x<m.
Hypothesis Tl : (toll d<=rowPrice d r x)%Z.
Variables (h s:nat).
Hypothesis S3 : s<=3.
Hypothesis Es : x=thirdDate h+s.
Theorem tall_row mg fr : (valueAt d r (m-1) 0<=AP (dP d))%Z -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,x,m,lin3e729_caller.returnFields d r x) (fr,3) (frontOf s,3).
Proof.
 intros Zr R0 R1. assert (N9:9<=x) by (rewrite Es;unfold thirdDate;lia).
 exact (lin3xt0_tall.tall_link_lean k (S j) mg d r x m fr h s K ltac:(lia) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_size k j K J)
   (conj eq_refl (proj2 (lin3xu0_row.row_basic k j K J))) (lin3xu0_row.row_rapid k j K J) (lin3xu0_row.row_marked k j K J Lr) (lin3ya2_lean.row_lean k j x K J ltac:(lia) (le_n _)) Um Tl Zr S3 Es R0 R1).
Qed.
End Paid.
(* Marker 0 gone at the last date h1 before the deadline S h1 *)

Theorem gone_row h1 h s mg fr : x<h1 -> (toll d<=rowPrice d r x)%Z -> lin3f56_lean.clearOK d r x -> s<=3 -> x=thirdDate h+s ->
 wideMarker d r x+2<=x/2 -> 0<wideMarker d r (h1-1) -> lin3exv_edge.spentMark d r h1 -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,x,S h1,lin3e729_caller.returnFields d r x) (fr,3) (frontOf s,3).
Proof.
 intros U Tl Cl S3 Es A Last (Ov & C64 & A0 & A1) Nf R0 R1.
 assert (N9:9<=x) by (rewrite Es;unfold thirdDate;lia). pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (lin3xu0_row.row_rapid k j K J) as Rp.
 destruct (lin3xi2_gone.ap_room k j d r K (lin3xu0_row.row_is k j K J)) as (Ar & Au).
 destruct (lin3xu0_row.row_ready k j K J Lr) as (Vi & Li & _ & _ & _ & Mk).
 assert (Z0:wideMarker d r h1=0) by exact (lin3x92_cap.marker_gone d r h1 Ov).
 assert (Two:1<wideMarker d r (h1-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);(clear - N9 U;lia)|(clear - A0 Ar;lia)|(clear - A1 Ar;lia)]).
 assert (Rd:lin3e729_row.readyRow d r (S j) x h1) by (intros _;exact (lin3xu0_row.row_ready k j K J Lr)).
 destruct (lin3i12_keep.row_form d r (S j) x h1 Pl Rp Cl ltac:(lia) ltac:(lia) U Rd (lin3i49_form.retreat_two (S j)) Tl
   (lin3xu0_row.row_fund k j K J (x-1) ltac:(lia)) A Last) as (Ok & Gd & Pf & Sv).
 pose proof (proj2 (lin3e695_edge.first_iff d r x Vi Rp) Tl) as Fi. pose proof (lin3e695_edge.forced_fit d r x Rp Fi) as Fo.
 pose proof (lin3e716_turn.digits_from d r (S j) x Vi Li Mk Fo h1 ltac:(lia)) as Dg.
 destruct (lin3w12_rowg.slot_any d r h s x (lin3xu0_row.row_reg k j K J) (proj1 (proj2 Pl)) lam2 S3 Es early) as (Bk & Bf).
 intros fl lo hi ws Lo Hi Rest. refine (lin3xi2_link.link_gone mg d r x h1 _ (fr,3) fl lo hi ws _ _).
 - unfold lin3xi2_link.rowGuardN. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[lia|]. split;[exact U|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Pf|].
   split;[rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|]. split.
   { intros T y Hy. refine (lin3x92_scan.zero_fee d r x h1 y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 T _).
     assert (T0:(0<=toll d)%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;(clear - Wd;lia));(clear - Ar W1;lia)).
     rewrite lin3e93_sweep.p4_eq. lia. }
   split;[reflexivity|]. split;[exact Nf|]. split;[exact (lin3v11_tie.botOK_2 _ _ _ Bk)|]. split;[exact Lo|lia].
 - rewrite (lin3v11_tie.botG_2 _ _ _ Bk),Bf. exact Rest.
Qed.
End Row.
End lin3xu0_walk.
