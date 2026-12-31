(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia Znumtheory Zpow_facts.
From L3 Require e111_conv_to_int lin3xt6_route.
From L3 Require Import e488_to_e607_rise e702_to_xu6_ser landing b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e108_to_xv8_fall
 e122_to_i44_rear e137_to_e293_walk e17_to_e54_endl e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift
 e237_to_xx0_contact e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e450_to_xw2_fold e494_to_h10_route e556_to_i44_tape
 e702_to_xd9_head e708_to_v21_tight e74_to_e96_ind e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi f01_to_xw2_walk f80_to_xv9_deep r2_to_r6_sym w58_to_xw2_room xv3_to_ya5_walk e726_to_xu2_inst xy4_to_xz6_num
 e478_to_e478_gen e39_to_w48_pow lin3xw8b_read h95_to_xx3_read e112_to_e216_room e724_to_xv5_poly e121_to_e202_path.
From L3 Require lin3b1_jump lin3e105_skel lin3e108_l1s lin3e134_tok lin3e17_ret lin3e35_kap lin3e707_cost lin3e93_sweep lin3e9_inv lin3f14_gap
 lin3h94_tail lin3k_phi lin3r_round lin3r_rules lin3xx5_rest.
Import ListNotations.
From L3 Require lin3e705_end.
Unset Lia Cache. Unset Nia Cache.
Local Notation produced := lin3e222_pair.produced.

Module lin3xu9_lift.
(* The cascade at a stop's merge (pair two).  X = 4^PK, A = the merge's deficit. *)
Import lin3r_rules lin3b2_rle lin3d28_dd lin3e9_unit lin3e20_asc lin3e20_zone lin3e525_tick lin3e774_residue lin3e38_sz lin3e35_kap lin3e35_wok
 lin3e775_bill lin3e775_walk lin3e223_place lin3e93_sweep lin3m2_ahalf lin3e17_ret lin3xu2_fall lin3xu2_core lin3xu9_mark lin3xu9_visit lin3xu9_price
 lin3xv3_num.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Lemma drops_h ka : (3<=ka)%nat -> (2<=hK ka /\ 4*hK ka+10<=PK ka)%nat.
Proof. intro K. pose proof (h_bd ka K). pose proof (P_l ka K) as L. unfold lK in L. pose proof (LpN_lin (ka-1)). lia. Qed.
Definition gapSize ka w := 2*p4 (upperP ka)<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Lemma upper_square ka : 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka).
Proof.
 unfold upperP. rewrite lin3e724_tok.next_square.
 pose proof (scale_pos (PK ka)). unfold scale in *. nia.
Qed.
(* Bounds common to all three payments. *)
Lemma size_nums ka : (3<=ka)%nat -> let P:=PK ka in (4<=P)%nat /\ 1000000<=scale P /\ p4 (P0K ka)<=scale P /\ 1000000*scale P<=scale P*scale P /\ Z.of_nat P<=scale P.
Proof.
 intro K. pose proof (regP ka K) as Rg. pose proof (n_A (PK ka) Rg) as NA. fold (scale (PK ka)) in NA. pose proof (A_big (PK ka) Rg) as AB. fold (scale (PK ka)) in AB. pose proof (proj1 Rg) as Big. cbv zeta.
 pose proof (scale_mono (P0K ka) (PK ka) ltac:(unfold PK;lia)) as M. rewrite (p4_eq (P0K ka)). fold (scale (P0K ka)).
 assert (XX:1000000*scale (PK ka)<=scale (PK ka)*scale (PK ka)) by (apply Z.mul_le_mono_nonneg_r;lia). repeat split;lia.
Qed.
(* Any paid visit leaves the same tape: one marker per drop, a gap and the
   short word. The labels in seen were already on the stack at the entry. *)
Theorem visit_drops (Price:nat->nat->Prop) ka x start j seen ws q n T v w (R:list run) : let P:=PK ka in
 (3<=ka)%nat -> (j<=P0K ka+1)%nat ->
 fallsTo P j x (seen++ws) q n T v -> childOf start ws q n T v ->
 endSizes P (p4 (P0K ka)+2) (64*p4 P) (seen++ws) n T v ->
 shortCost q n T<=Z.of_nat w-4 -> Price (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T)) ->
 let hd:=Z.to_N (List.hd v (seen++ws)-2) in let Bs:=Z.to_N v::leftOf (seen++ws) in
 exists vs g p rest Rt,dropsRearG Price ka vs g p rest Rt R /\
  lin3e707_token.broad ka hd /\ ge2 Bs /\
  lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
  forall l,start l (Dd *> [S0]^^w *> den R 0inf) -[tm]->+ Walk l (Z.to_N v::leftOf ws) (g+2)%N Rt.
Proof.
 intros P K J (Lw & W6 & V6 & N & Sum & _) (i & m & c & Bi & Run) ((_ & Nl & T0 & _ & Tm) & T8 & Mk) Sc Paid hd Bs.
 destruct (size_nums ka K) as (Big & XB & _ & _ & PX). fold P in Big,XB,PX.
 pose proof (upper_square ka) as Up. fold P in Up.
 pose proof (scale_mono n P (proj2 N)) as Np. pose proof (scale_pos n) as Sn.
 destruct (gap_range (scale P) n T (proj1 N) Np XB ltac:(lia) Tm) as (_ & _ & G4 & G).
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Low:p4 (P0K ka)<=scale n) by (rewrite p4_eq;apply scale_mono;lia).
 assert (Sq:scale n<=scale n*scale n) by (rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;clear -Sn;lia).
 destruct (short_walk q n T v i m c (N.of_nat w) (leftOf ws) 0inf R Bi V6 ltac:(rewrite nat_N_Z;exact Sc)) as (_ & Tk & _).
 set (tk:=shortToken n T) in *. set (sc:=shortCost q n T) in *.
 set (Rt:=sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 destruct (marker_trail ka (seen++ws) v (Z.to_N (tk-2)) Rt Mk) as (vs & Lv & Bv & Gap). inversion Bv as [|? ? Bh Bvs];clear Bv.
 exists vs,(Z.to_N (tk-2)),(q+n+2)%nat,(Z.to_nat (Z.of_nat w-4-sc)),Rt.
 split.
 { unfold dropsRearG. fold P. split;[lia|]. split;[lia|]. split;[exact Bvs|]. split;[unfold tk;lia|]. split;[exact G4|]. split;[|exact Paid].
   unfold Rt. rewrite sRuns_den,lin3d40_bridge.den_cons1. replace (S (q+n+2)) with (q+n+3)%nat by lia. rewrite Z_N_nat. reflexivity. }
 split;[exact Bh|]. split.
 { constructor;[lia|]. apply Forall_rev,Forall_map. eapply Forall_impl;[|exact W6]. intros z Z6. cbv beta in Z6. lia. }
 split;[exact Gap|]. intro l0.
 destruct (short_walk q n T v i m c (N.of_nat w) (leftOf ws) l0 R Bi V6 ltac:(rewrite nat_N_Z;exact Sc)) as (Hc & _ & Sw).
 specialize (Run (N.of_nat w) l0 (den R 0inf) Hc). rewrite Nat2N.id in Run.
 refine (evstep_progress_trans _ _ _ _ Run _). fold tk sc in Sw. rewrite nat_N_Z in Sw.
 replace (Z.to_N (tk-2)+2)%N with (Z.to_N tk) by (clear - Tk;lia). exact Sw.
Qed.
Lemma gap_wide ka w : gapSize ka w -> gapSizeR ka w.
Proof.
 intros ((G1 & G2) & G3). pose proof (upper_square ka) as U. change (scale (PK ka)) with (4^Z.of_nat (PK ka)) in U. rewrite <-!p4_eq in U.
 assert (0<=p4 (PK ka)*p4 (PK ka)) by apply Z.square_nonneg. split;[lia|exact G3].
Qed.
End lin3xu9_lift.

Module lin3xu9_high.
(* The cascade in front of a lean closing gap (the second crossing of a half refused in the six-gap; X = 4^PK, A = the merge's deficit two indices on, 32 X < A).
   The entry is a row's: the climber drops the marker of the closing gap and stands behind the surviving marker 6 LpN P + 2 (lin3xu2_enter.enter_high).
   high_drops : on strip j = S i the walk leaves the lean head 6 LpN P, then i+1 dropped markers, a gap and the word WOv(p+1), p + i + 1 = 2 PK + 2
   (dropsRearG). *)
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3e9_unit lin3e9_inv lin3e20_asc lin3e35_hcr lin3e35_kap
 lin3e35_wok lin3e774_residue lin3e108_end lin3e772_index lin3xd9_head lin3e93_sweep lin3e38_sz lin3xu2_fall lin3xu2_core lin3xu9_visit lin3xv3_num
 lin3xv3_price lin3ya5_price.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
(* A price in this range lands at the scale P-1. *)
Lemma high_room ka x : (3<=ka)%nat ->
 let P:=PK ka in let q:=(P-1)%nat in
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=70*scale P ->
 6<=UKg q-UKg P+x<=AP q+1.
Proof.
 intros K P q Low Pos. destruct (scaleP ka K) as (r & R & _ & B). fold P in R.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (kap_K ka K) as A. fold P in A.
 unfold chargeAt in Pos,Low. fold P in Pos,Low.
 pose proof (AP_UKg q ltac:(lia)) as Aq. pose proof (UKg_gen q ltac:(lia)) as Uq. pose proof (kap_kapG q) as Kq. rewrite Kq in Uq.
 pose proof (lin3e35_cst.kapG_le 3 q) as Kl.
 assert (UP:UKg P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by (rewrite UKg_gen,A by lia;lia).
 pose proof (pow4_L P) as Sp. fold (scale (S P)) in Sp. rewrite scaleS in Sp.
 pose proof (pow4_L q) as Sq. fold (scale (S q)) in Sq. rewrite <-R in Sq.
 clear Kq A. lia.
Qed.
(* The register enters behind the six-gap marker, whatever it does next. What its walk Bs leaves behind that marker is the new trail. *)
Lemma high_turn ka x s n G : let P:=PK ka in
 (3<=ka)%nat -> atRoot ka x -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=70*scale P ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x ->
 exists a b G',highSlot P x a b G' /\
 forall Bs tok W t Tl,ge2 (Bs++[N.of_nat (6*Lp P+2)]) -> (2<=tok)%N ->
  lin3e9_ret.gapsR (Bs++[N.of_nat (6*Lp P+2)]) ([S0]^^(N.to_nat (tok-2)) *> den W 0inf)=[S0]^^(N.to_nat (6*LpN P)) *> Tl ->
  (forall l,lin3e775_base.pos (P-1) a b G' P l t -[tm]->+ Walk l Bs tok W) ->
  forall l0,Arr l0 [] P s n G (trailR [(6*LpN P)%N] (trainR (dts P) t)) -[tm]->+
   lin3e13_turn.ready (ls l0 (btoks [6+3*s+n]%N)) ([S0]^^(N.to_nat (6*LpN P)) *> Tl).
Proof.
 intros P K Mod Lo Up Hs Hx. pose proof (high_room ka x K Lo Up) as Range. fold P in Range.
 destruct (scaleP ka K) as (q & Eq & H & B). fold P in Eq. replace (P-1)%nat with q in Range by lia.
 pose proof (regP ka K) as Rg. fold P in Rg.
 assert (Land:Lands q (UKg q-UKg P+x)).
 { replace (UKg q-UKg P+x) with (x-UKg P+UKg q) in * by lia. exact (root_lands ka q x K ltac:(lia) Mod Range). }
 pose proof (six_wide P ltac:(lia)) as SW. rewrite <-(Z2N.id (UKg q-UKg P+x)) in Land by lia.
 destruct (lin3xu2_enter.enter_high P s n G x Rg Hs Hx ltac:(replace (P-1)%nat with q by lia;lia)
   ltac:(replace (P-1)%nat with q by lia;refine (landing q _ _ _ Land _);[lia|unfold lin3e525_tick.sixGap;lia])) as (a & b & G' & Slot & Go).
 exists a,b,G'. split;[exact Slot|]. intros Bs tok W t Tl HB T2 Gap Run l0.
 unfold Arr. cbn [trailR]. eapply evstep_progress_trans;[exact (Go l0 _)|].
 pose proof (lin3e20_asc.walk_ready (ls l0 (btoks [6+3*s+n]%N)) _ _ W HB T2) as Back.
 rewrite Gap,<-lin3e20_asc.Walk_ls in Back. exact (progress_evstep_trans _ _ _ _ (Run _) Back).
Qed.
Theorem high_drops ka (side:bool) x s n G i (w:nat) R :
 let P:=PK ka in
 (3<=ka)%nat -> atRoot ka x -> 32*scale P+64*Z.of_nat P+1000<=chargeAt P x -> 2*chargeAt P x<=69*scale P -> (S i<=P0K ka)%nat -> onStrip P (S i) x ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x -> gapSizeR ka w ->
 exists vs g p rest Rt,
 dropsRearG (lin3ya5_price.wordPriceB ka side) ka vs g p rest Rt R /\
 forall l0,Arr l0 [] P s n G (trailR [(6*LpN P)%N] (train Long P w (den R 0inf))) -[tm]->+
  lin3e13_turn.ready (ls l0 (btoks [6+3*s+n]%N)) ([S0]^^(N.to_nat (6*LpN P)) *> den (lin3e20_zone.trailRuns (vs++[g]) Rt) 0inf).
Proof.
 intros P K Mod Lo Up I2 Str Hs Hx [W W4].
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (scale_pos P) as X0.
 destruct (high_turn ka x s n G K Mod Lo ltac:(fold P;lia) Hs Hx) as (a & b & G' & Slot & Turn). fold P in Slot,Turn.
 destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4.
 destruct (lin3xu9_lift.size_nums ka K) as (Big & XB & PX & XX & _). fold P in XB,PX,XX.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 fold P in W. rewrite p4_eq in W. fold (scale P) in W.
 pose proof (high_visit P (hK ka) x a b _ i (P0K ka) P Rg H2 ltac:(lia)
   (lin3v04_base.base_apart ka x K Mod) Slot Str ltac:(lia)) as Vis.
 destruct (cascadeH P i x) as [ws [[[q1 n1] T] v]]. destruct Vis as (Fl & Ch & Sizes).
 pose proof (proj1 (proj2 Sizes)) as T8. pose proof (proj1 (proj2 (proj2 (proj1 Sizes)))) as Tneg.
 destruct (small_or_top P x (S i) _ _ _ _ _ ltac:(lia) Str Fl T8) as [Tn2 | [Bad _]];[|discriminate].
 pose proof Fl as (_ & _ & _ & Hn & Sum & _).
 destruct (word_paid ka side q1 n1 T w K ltac:(fold P;lia) ltac:(fold P;lia) ltac:(lia) XB ltac:(fold P;clear -Big Pe Hn Sum I2 Tn2 PX XB W;lia) W4) as (Sc & Paid).
 destruct (lin3xu9_lift.visit_drops (wordPriceB ka side) ka x _ (S i) [sixLabel P] ws q1 n1 T v w R K ltac:(lia)
   Fl Ch Sizes Sc Paid) as (vs & g & p & rest & Rt & Rear & _ & HB & Gap & Run).
 cbn [app List.hd] in HB,Gap. replace (Z.to_N (sixLabel P-2)) with (6*LpN P)%N in Gap by (clear;unfold sixLabel;lia).
 assert (El:Z.to_N v::leftOf (sixLabel P::ws)=(Z.to_N v::leftOf ws)++[N.of_nat (6*Lp P+2)]).
 { unfold leftOf. cbn [map rev app]. replace (Z.to_N (sixLabel P)) with (N.of_nat (6*Lp P+2)) by (clear;unfold sixLabel;rewrite LpN_eq;lia). reflexivity. }
 rewrite El in HB,Gap. exists vs,g,p,rest,Rt. split;[exact Rear|].
 apply (Turn _ (g+2)%N Rt _ _ HB (N.le_add_l 2 g));[|exact Run]. replace (g+2-2)%N with g by lia. exact Gap.
Qed.
End lin3xu9_high.

Module lin3xu9_site.
(* The merge of the first half allows any number of dropped markers. *)
Import lin3e221_place lin3e223_place lin3e35_kap lin3e92_inv.
Local Open Scope nat_scope.
Local Opaque upperP.
Lemma gap_two ka i t j d s x : 3<=ka -> lin3e221_blocks.enables ka j d ->
 lin3e224_rear.carryData ka i t s x -> lin3e223_cycle.gates ka i t ->
 lin3xu9_lift.gapSize ka (lowerGap ka j d (bigToken s x)).
Proof.
 intros K One C A.
 destruct (lin3f16_price.carried_token _ _ _ _ _ K A C) as ((T1 & T2) & T3).
 pose proof (lin3f14_gap.enabled_rem _ _ _ K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA.
 pose proof (lin3xu9_lift.upper_square ka) as Uq. unfold lin3e774_residue.scale in Uq.
 pose proof (lin3e38_sz.A_big _ R) as Big.
 set (a:=(4^Z.of_nat (PK ka))%Z) in *.
 assert (Sq:(a<=a*a)%Z) by (clear - Big;nia).
 unfold lin3xu9_lift.gapSize,lowerGap. split;[lia|lia].
Qed.
Local Open Scope Z_scope.
Theorem merge_window k i t :
  let X := 4^Z.of_nat (PK k) in
  (3<=k)%nat -> expOK i (2+t) -> lin3e221_blocks.enables k i t ->
  ~lin3e220_merge.wide_band k i (2+t) ->
  352*X < 15*lin3e701_range.deficit k i (2+t) <= 480*X.
Proof.
  intros X K E [_ C] L. assert (J : (2<=2+t)%nat) by lia.
  apply (proj1 (lin3e134_tok.Price.token_tests k i _ K E)) in C. unfold X. split.
  - unfold lin3e220_merge.wide_band in L. unfold lin3e701_range.deficit. lia.
  - destruct (lin3e134_tok.Price.compare_price _ _ _ K E) as (B & Hi & _).
    pose proof (Hi 5 1 ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3xu9_site.

Module lin3ya5_lift.
(* The gap produced by the fourth merge has at least 4096/15 X²
   cells. This covers the uniform budget on every shorter descent. *)
Import lin3e774_residue lin3e35_kap lin3e223_place lin3e93_sweep lin3e221_blocks.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition quadGap ka w : Prop := 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat w /\ Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Theorem produced_gap ka i t : (3<=ka)%nat -> enables ka (i+2) (S t) -> enables ka (i+4) (S t) -> quadGap ka (produced ka i t).
Proof.
 intros K M E. destruct (lin3f14_gap.cycle_band ka i t K M E) as (L & U & R).
 split;[exact L|]. split;[|exact R].
 pose proof (lin3xu9_lift.upper_square ka). unfold scale in *. lia.
Qed.
End lin3ya5_lift.

Module lin3xx5_walk.
(* The number of dropped markers and the width of the frozen word add
   to 2*PK+2. Each marker delays entry by one and saves one in the read.
   A second word costs 2*PK+7-x, even when the first uses a rung. *)
Import lin3b2_rle lin3e108_l1s lin3e35_kap lin3e709_walk lin3e707_token lin3e20_zone lin3i03_meter lin3e105_skel lin3f11_walk lin3e51_wakef
 lin3e223_place lin3e93_sweep lin3xt6_core lin3e216_room.
Local Open Scope nat_scope.
Definition due k b (four:bool) p rest := lin3ya5_price.wordPriceB k b p rest \/
 (four=true /\ p=2*PK k+2 /\ lin3xw8b_num.rungB b (PK k) (N.of_nat rest)).
Theorem short_walk r k x f w0 t u n v vs p os g rest (four:bool) G0 d0 :
 p+length vs=2*PK k+2 -> P0K k+1<=p ->
 x<=1 -> (1<=r<=536870911)%Z -> 3<=k ->
 seriesW k v n t u os -> 4<=u<=P0K k -> 1<=n<=P0K k -> t<=8 -> 64<=w0<=3*PK k+20 ->
 broad k v -> Forall (broad k) vs -> (p4 (P0K k)<=Z.of_N g<=64*p4 (upperP k))%Z -> rN g=0 ->
 due k (lastSide f u) four p rest -> (four=true -> lin3f15_child.rearPrice k G0 /\ rN (N.of_nat G0-bneed (2*PK k+3))=3) ->
 frontAt x r (p4 (PK k)) (facing f) w0 2 d0 ->
 exists obj len e,StepM d0 obj len e /\
  frontAt x (r+1) (p4 (upperP k)) (if four then FV else F1)
   (w0+u*(PK k+3)+n-t+(if four then 4*PK k+10 else 2*PK k+5)+(if lastSide f u then 0 else 1))
   3 e /\
  (forall R Rr,den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den (if four then lin3e20_zone.runsB (lin3e35_kap.PK k) (Some (N.of_nat G0)) Rr else Rr) 0inf ->
    den (runsL k os (trailRuns (vs++[g]) R)) 0inf=obj (den Rr 0inf)).
Proof.
 intros Pj Pl X R K Ser U N T W Bv Bvs Bg Res Price Rear F.
 destruct (lin3xs8_wcore.wide_finish r k x f w0 t u n v os d0 (vs++[g]) (v::vs) g
   X R K Ser U (proj2 N) T W eq_refl ltac:(cbn [length];lia) (Forall_cons _ Bv Bvs) Bg F)
   as (c & obj & len & s & Run & C & Ph & Eq).
 assert (c=0) by (destruct C as [->|[E _]];[exact Res|discriminate]). subst c.
 destruct (lin3h96_series.scales k u K U) as ((Big & _) & PKe & UPe & Mu & Mu4 & Sq & Mv & Cl).
 set (b:=lastSide f u) in *.
 set (w1:=w0+u*(PK k+3)+n-t+S (length vs)).
 assert (Q:w1+t=w0+u*(PK k+3)+n+1+length vs) by (unfold w1;lia).
 assert (M:frontAt x (r+1) (p4 (upperP k)) (if b then F1 else FE) w1 0 s) by (destruct b;exact Ph).
 pose proof (lin3v23_word.ceiling_limit k) as Lim.
 destruct (lin3xw8b_read.word_read b x (r+1) (PK k) (P0K k) p (N.of_nat rest) 3 (if four then Some (N.of_nat G0) else None) w1 s
   X ltac:(lia) (lin3ya5_price.level_floor k K) ltac:(lia)
   ltac:(destruct four;[destruct (Rear eq_refl) as ((Bc & G) & Rb);split;[right;reflexivity|];
     refine (conj Bc (conj (conj (Z.le_trans _ _ _ (compare_p4 (2*PK k+3) (upperP k) ltac:(lia)) (proj1 G)) (proj2 G)) Rb))|reflexivity])
   ltac:(destruct Price as [Fit|(-> & Ep & Ro)];[left;exact Fit|right;split;[exact Ep|split;[discriminate|exact Ro]]])
   ltac:(clear -Q W T N Pj Big PKe Mu Mu4 Sq Mv Cl Lim;destruct four,b;cbn [lin3ya4_miss1.wordWidth];unfold lin3v23_word.wordGrowth;lia) M) as (word & cost & e & Read & Out & Word).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Run Read)|]. split.
 - match type of Out with frontAt _ _ _ _ ?z _ _ => match goal with |- frontAt _ _ _ _ ?y _ _ => replace y with z end end.
   + destruct four;exact Out.
   + clear - Q Pj T. destruct four,b;cbn [lin3ya4_miss1.wordWidth];unfold lin3v23_word.wordGrowth;lia.
 - intros R0 Rr H. cbv beta. rewrite Eq,H,<-Word,lin3e17_ret.sRuns_den. cbn [den]. rewrite Nat2N.id. destruct four;reflexivity.
Qed.
End lin3xx5_walk.

Module lin3xx5_lift.
(* Only a full-height word with no dropped marker needs a precise price. *)
Import lin3b2_rle lin3e9_inv lin3e774_residue lin3e775_seed lin3e772_index lin3e35_kap lin3e448_cross lin3e701_range lin3e775_walk lin3ya5_price
 lin3e221_blocks lin3e92_inv lin3xv3_price.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation quadGap := lin3ya5_lift.quadGap.
Import lin3e20_asc lin3e9_unit lin3e38_sz lin3e35_wok lin3xu2_core lin3xu9_visit lin3r_round.
Local Opaque KR.
Definition exactOK ka b c w : Prop := let P:=PK ka in let X:=scale P in
 352*X<15*c<=480*X /\
 (15*c<=472*X ->
   let r:=Z.of_nat w-4-shortCost P P (24*X-c) in
   0<=r /\ lin3xw8b_num.readyB b P (Z.to_N r) 3).
(* Both mergers contact the same two strips. A full-height word can
   require a rung only when an older word must also be read. *)
Definition basePay ka b (four:bool) c w :=
 if four then quadGap ka w /\ exactOK ka b c w
 else lin3xu9_lift.gapSize ka w /\ 352*scale (PK ka)<15*c<=480*scale (PK ka).
Theorem base_read ka b four i t : (3<=ka)%nat -> valOKh ka i (2+t) ->
 forall l w R c,basePay ka b four (deficit ka i (2+t)) w -> before_merge ka i t w l (den R 0inf) c ->
 exists hd vs g p rest Rt Bs,lin3e707_token.broad ka hd /\ lin3xv3_num.dropsRearG (lin3xx5_walk.due ka b four) ka vs g p rest Rt R /\ ge2 Bs /\
  lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (lin3e20_zone.trailRuns (vs++[g]) Rt) 0inf /\
  c -[lin3r_rules.tm]->+ Walk (ls l (btoks (blocks ka i t))) Bs (g+2)%N Rt.
Proof.
 intros K V l w R c Pay (_ & a0 & b0 & G & Ct & ->). pose proof (remT_resH ka K i (2+t) V) as Root.
 set (P:=PK ka). set (x:=remT ka i (2+t)).
 assert (Bounds:quadGap ka w /\ 352*scale P<15*chargeAt P x<=480*scale P).
 { destruct four;[exact (conj (proj1 Pay) (proj1 (proj2 Pay)))|].
   destruct Pay as (((L & H) & Mod) & Bd). split;[|exact Bd].
   pose proof (lin3xu9_lift.upper_square ka). unfold quadGap;lia. }
 destruct Bounds as (Gap & Bd). destruct (lin3xu9_lift.size_nums ka K) as (Big & XB & PX & _).
 destruct (lin3xu2_core.strip_at P x 1 (proj1 Bd)) as (j & J & St).
 { unfold lin3e775_seed.lowStart. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by (unfold P;lia). rewrite scaleS. lia. }
 pose proof (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4. assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 pose proof (slot_visit P (hK ka) x a0 b0 G j (P0K ka) P (regP ka K) H2 ltac:(lia) (lin3v04_base.base_apart ka x K Root) Ct St ltac:(lia)) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & Sizes). pose proof (proj1 (proj2 Sizes)) as T8.
 destruct Gap as (W & Wh & W4).
 fold P in Big,XB,PX,W. pose proof Fl as (_ & _ & _ & N & Sum & Tn & _).
 assert (Bill:192*(scale P*scale P)-32*(scale n*T)<=Z.of_nat w -> shortCost q n T<=Z.of_nat w-4 /\ lin3xx5_walk.due ka b four (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))).
 { intro B. destruct (word_paid ka b q n T w K ltac:(fold P;lia) ltac:(fold P;lia) ltac:(unfold marginSize in Tn;lia) XB (conj B Wh) W4) as [Cost Price]. exact (conj Cost (or_introl Price)). }
 assert (Paid:shortCost q n T<=Z.of_nat w-4 /\ lin3xx5_walk.due ka b four (q+n+2)%nat (Z.to_nat (Z.of_nat w-4-shortCost q n T))).
 { destruct (small_or_top P x j ws q n T v ltac:(lia) St Fl T8) as [Small|(-> & -> & -> & ->)].
   - apply Bill;lia.
   - destruct four.
     + destruct Pay as (_ & Exact). change (exactOK ka b (chargeAt P x) w) in Exact.
       destruct (proj2 Exact (lin3xu2_core.strip_zero P x St)) as [R0 Ready]. fold P in R0,Ready. unfold lowStart.
       split;[lia|]. unfold lin3xx5_walk.due,lin3ya5_price.wordPriceB. rewrite Z_nat_N. replace (P+P+2)%nat with (2*P+2)%nat by lia. fold P.
       destruct Ready as [Fit|Rung];[left;exact Fit|right;exact (conj eq_refl (conj eq_refl Rung))].
     + destruct Pay as (((Lo & _) & _) & _). pose proof (lin3xu9_lift.upper_square ka) as U. fold P in U.
       assert (B:scale P*(-lowStart P x)<=scale P*(8*scale P)) by (apply Z.mul_le_mono_nonneg_l;lia).
       rewrite Z.mul_opp_r in B. apply Bill;lia. }
 destruct (lin3xu9_lift.visit_drops _ ka x _ j [] ws q n T v w R K ltac:(lia) Fl Ch Sizes (proj1 Paid) (proj2 Paid))
   as (vs & g & p & rest & Rt & Rear & Bh & HB & Gap & Run).
 eexists. exists vs,g,p,rest,Rt. eexists. exact (conj Bh (conj Rear (conj HB (conj Gap (Run (ls l (btoks (blocks ka i t)))))))).
Qed.
End lin3xx5_lift.

Module lin3xx5_core.
(* The amount m of the pair is a multiple of a high power of two, D = 2^(2h). Three times the rest behind the word
   is then a small constant modulo D, as for a row, so the rest misses the thin set (lin3xy4_rest.thinL_none)
   and the word can be read. v_band bounds the exponent from below. *)
(* The exponential beats the square, which bounds the cost of a row. *)
Import lin3xx5_rest.
Local Open Scope Z_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation scale := lin3e774_residue.scale.
Local Notation PK := lin3e35_kap.PK.
Local Notation N4 := (1021*256*1021).
Lemma exp_square n : 480<=n -> 2^26*n^2<=2^(2*n/5).
Proof.
 intro N. set (p:=Z.to_nat (n/5)).
 assert (S:0<=n^2<=(8*Z.of_nat p+20)^2) by (split;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;unfold p;lia]).
 pose proof (lin3e707_cost.fine_cost p (Z.to_nat (n^2)) ltac:(unfold p;lia) ltac:(rewrite Z2Nat.id;lia)) as H.
 unfold e111_conv_to_int.lin3e111_marg.BQ,lin3e93_sweep.passesZ in H. rewrite Z2Nat.id in H by lia.
 apply (Z.le_trans _ (lin3e93_sweep.p4 p));[lia|]. rewrite lin3e93_sweep.p4_eq. change 4 with (2^2).
 rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;unfold p;lia.
Qed.
(* At a date with i >= 4*d+8 the amount has exponent s = 4*i-6-8*d,
   hence s >= 8*d+26. Use the upper estimate 1021^d <= 2^(10*d)
   to bound pK in terms of s. *)
Lemma v_band k d s : (3<=k)%nat -> 0<=d -> 8*d+26<=s ->
 2^pK k<=7*(N4*((1479*lin3e83_law.cqK k*1021^d)*2^s)) -> 2*pK k/5<=s.
Proof.
 intros K D S0 M.
 assert (B1:lin3e83_law.cqK k<=2^(2*Z.of_nat k+5)).
 { unfold lin3e83_law.cqK,lin3e83_law.uK. rewrite Z.pow_add_r by lia. change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia.
   assert (2^6<=2^(2*Z.of_nat k)) by (apply Z.pow_le_mono_r;lia). change (2^5) with 32. change (2^6) with 64 in H. clear - H;lia. }
 assert (B2:1021^d<=2^(10*d)).
 { rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l. lia. }
 assert (B3:2^pK k<=2^42*2^(2*Z.of_nat k+5)*2^(10*d)*2^s).
 { eapply Z.le_trans;[exact M|]. rewrite !Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg;[unfold lin3e83_law.cqK,lin3e83_law.uK;pose proof (Z.pow_nonneg 4 (Z.of_nat k) ltac:(lia));lia|
     |apply Z.pow_nonneg;lia|exact B2].
   change (2^42) with 4398046511104. lia. }
 rewrite <-!Z.pow_add_r in B3 by lia.
 apply Z.pow_le_mono_r_iff in B3;[|lia|lia].
 pose proof (lin3e92_crossz.pK_big k). apply Z.div_le_upper_bound;lia.
Qed.
Theorem edge_core k b c (w:nat) m h o : (3<=k)%nat -> let P:=PK k in let a:=2^pK k in let X:=scale P in
 60*Z.of_nat w=1021*Bp a*m*(128*X+1025)+16384*(X*X)-39296*X-61440*(a*X)-163840*(lin3e83_law.uK k*X)-2400*a-6400*lin3e83_law.uK k-1164 ->
 352*X<15*c<=472*X -> 4096*(X*X)<=15*Z.of_nat w /\ Z.of_nat w<=2048*(X*X) /\ Z.of_nat w mod 4=3 ->
 m=4*2^(2*h)*o -> 0<o -> 0<=h -> 5*(N4*m)<a -> 2*pK k/5<=2+2*h ->
 let r:=Z.of_nat w-4-lin3e775_walk.shortCost P P (24*X-c) in 0<=r /\ lin3xw8b_num.readyB b P (Z.to_N r) 3.
Proof.
 intros K P a X Hw (Lc & Hc) (Wl & Wu & W4) Hm O0 H0 Hsz Sv.
 pose proof (lin3e42_fast.regA_PL k 0 K) as RA. change (lin3e38_lvl.PL k 0) with P in RA.
 assert (HX:X=16*(a*a*a*a)) by (unfold X,P,lin3e774_residue.scale;rewrite <-lin3e93_sweep.p4_eq;exact (lin3xe0_num.p4PK k K)).
 assert (Pe:Z.of_nat P=2*pK k+2) by (unfold P,lin3e35_kap.PK,lin3e83_law.pK;lia).
 pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as U1. pose proof (lin3e92_crossz.pK_l k) as Pl.
 assert (U7:4^3<=lin3e83_law.uK k) by (unfold lin3e83_law.uK;apply Z.pow_le_mono_r;lia). change (4^3) with 64 in U7.
 pose proof (exp_square (pK k) ltac:(clear - U1 Pl U7;lia)) as Big.
 pose proof (Z.pow_le_mono_r 2 _ _ ltac:(lia) Sv) as Bs. set (D:=2^(2*h)) in *.
 assert (Es:2^(2+2*h)=4*D) by (unfold D;rewrite Z.pow_add_r by (clear - H0;lia);reflexivity). rewrite Es in Bs.
 assert (D0:0<D) by (clear - H0;apply Z.pow_pos_nonneg;lia).
 assert (Sp:2+2*h<=pK k) by (apply (Z.pow_le_mono_r_iff 2);[lia|unfold lin3e83_law.pK;lia|rewrite Es;fold a;clear - Hm O0 D0 Hsz;nia]).
 assert (Ha:exists al,a=4*D*al) by (exists (2^(pK k-(2+2*h)));rewrite <-Es,<-Z.pow_add_r by (clear - H0 Sp;lia);unfold a;f_equal;ring). destruct Ha as (al & Ha).
 assert (U3:exists q,lin3e83_law.uK k=3*q+1) by exact (lin3xz3_num.four_mod3 k). destruct U3 as (q & Uq).
 intro r. unfold r. rewrite (lin3v08_short.short_cost_form P P P _ (proj1 (proj2 RA)) ltac:(lia)). clear r.
 pose proof (lin3xh4_merge.even_form P (24*X-c)) as Ef. fold X in Ef. pose proof (lin3xh4_merge.even_mod P (24*X-c)) as E4.
 set (E:=lin3e775_bill.shortE P (24*X-c)) in *. set (r:=Z.of_nat w-4-(E+6*Z.of_nat P+12)).
 assert (Hr:15*r=15*Z.of_nat w-15*(6*Z.of_nat P+16)-(480*(X*c)-11264*(X*X)-76)) by (unfold r;clear - Ef;lia).
 set (Kc:=320*lin3e83_law.uK k+18*Z.of_nat P+91).
 assert (Dv:(D | 3*r+Kc)).
 { apply (Z.gauss D 5);[|apply Zgcd_1_rel_prime,rel_prime_sym,rel_prime_Zpower_r;[clear - H0;lia|apply Zgcd_1_rel_prime;reflexivity]].
   exists (1021*Bp a*o*(128*X+1025)+al*((16*(a*a*a))*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400)).
   assert (Q:4*(5*(3*r+Kc))=4*((1021*Bp a*o*(128*X+1025)+al*((16*(a*a*a))*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400))*D)).
   { replace (4*(5*(3*r+Kc))) with (4*(15*r)+20*Kc) by ring. rewrite Hr.
     replace (4*(15*Z.of_nat w-15*(6*Z.of_nat P+16)-(480*(X*c)-11264*(X*X)-76))+20*Kc)
       with (60*Z.of_nat w-128*(X*(15*c))+45056*(X*X)+6400*lin3e83_law.uK k+1164) by (unfold Kc;ring).
     rewrite Hw,Hm. replace (4*((1021*Bp a*o*(128*X+1025)+al*(16*(a*a*a)*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400))*D))
       with (1021*Bp a*(4*D*o)*(128*X+1025)+(4*D*al)*((16*(a*a*a))*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400)) by ring.
     rewrite <-Ha. replace (a*(16*(a*a*a)*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400))
       with ((16*(a*a*a*a))*(61440*X-39296-61440*a-163840*lin3e83_law.uK k-128*(15*c))-2400*a) by ring. rewrite <-HX. ring. }
   clear - Q. lia. }
 assert (Pq:pK k<=pK k^2) by (clear - U1 Pl U7;rewrite Z.pow_2_r;nia).
 pose proof (lin3e38_sz.A_big _ (proj1 RA):1000000<=X) as AB.
 pose proof (lin3e38_sz.n_A _ (proj1 RA):12*Z.of_nat P+4<=4*X) as NA.
 assert (XX:1000000*X<=X*X) by (clear - AB;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Xc:X*(352*X)<=X*(15*c)<=X*(472*X)) by (clear - AB Lc Hc;split;apply Z.mul_le_mono_nonneg_l;lia).
 assert (R0:0<r) by (clear - Hr Wl XX Xc NA;lia). split;[exact (Z.lt_le_incl _ _ R0)|].
 assert (Top:(lin3xw2_room.topB b (2*P+2)<=2*P+2 /\ 2*P+1<=lin3xw2_room.topB b (2*P+2))%nat) by (clear;unfold lin3xw2_room.topB;destruct b;lia).
 pose proof (lin3xy4_rest.need_at P b RA) as Nd.
 destruct (lin3xw8b_num.pickL P _ _ (Z.to_N r) (proj1 Top) Nd _ 3 eq_refl ltac:(lia)) as [Thin|Ready].
 - intros _. rewrite Z2N.id,Nd by exact (Z.lt_le_incl _ _ R0). unfold r. clear - W4 E4. lia.
 - rewrite Z2N.id,lin3xu3_num.pnx_big by exact (Z.lt_le_incl _ _ R0). fold X. assert (XX2:X*X<=X*X*(X*X)) by (clear - XX AB;nia).
   clear - Hr Xc Wu XX2 NA. lia.
 - destruct (lin3xy4_rest.thinL_none P _ Kc h r _ (proj1 Top) ltac:(unfold Kc;clear - U7;lia) ltac:(exists (320*q+130);unfold Kc;clear - Uq Pe U7;lia) H0 ltac:(clear - Sp Pe Top;lia) Dv R0 Nd) as [];[|exact Thin].
   unfold lin3xw8b_num.thinF,lin3e714_train.limit,e111_conv_to_int.lin3e111_marg.BQ,lin3e93_sweep.passesZ.
   rewrite Nat2Z.inj_pow. replace (Z.of_nat (4*P+16)) with (8*pK k+24) by (clear - Pe;lia). fold D. unfold Kc. clear - Big Bs Pq U1 Pl U7 Pe. nia.
 - exact Ready.
Qed.
End lin3xx5_core.

Module lin3ya5_site.
(* A merge hides one token. In both short merges the index and the age of
   the stop determine the series behind it. Only the fourth pair
   leaves an older frozen word and needs the price on a specific side. *)
Import lin3r_rules lin3b2_rle lin3h05_origin lin3e787_stop lin3e227_relay lin3h94_tail lin3e137_cnt lin3e96_ind lin3e368_origin lin3e221_blocks
 lin3e451_pairs.
Local Open Scope nat_scope.
Definition shortRear k (four side:bool) :=
 lin3xv3_num.dropsRearG (lin3xx5_walk.due k side four) k.
(* The common end of a cascade and of a short merge: a head v, the
   dropped markers, a gap and the shorter child's word. *)
Definition droppedTail o m h t (four side:bool) (R:list run) c :=
 let k:=S m+2 in
 exists v vs g p rest Rt os dst,c -[tm]->+ dst /\ lin3e707_token.broad k v /\ shortRear k four side vs g p rest Rt R /\
  lin3f11_walk.seriesW k v t (tailSeedO o m+1) (turnsLeftO o m h) os /\
  tailAt o m (Lres m) os (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Definition mergeBand k j d (four side:bool) w :=
 let i:=mergeIndex four j in let t:=mergeAge four d in
 if four then w=produced k j d /\ lin3xx5_lift.exactOK k side (lin3e701_range.deficit k i (2+t)) w
 else lin3xu9_lift.gapSize k w.
Theorem merge_tail o m Q (four side:bool) w (R:list run) c :
 let k:=S m+2 in let pairs:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=mergeHead four pairs in let t:=mergeAge four d in let i:=mergeIndex four j in
 let a:=firstIndex o h in
 let left:=leftFrom k a (Lres m) in
 2*pairs+12<=cntA m o ->
 stopAt k j d four Shorter ->
 mergeBand k j d four side w -> lin3e448_cross.before_merge k i t w left (den R 0inf) c -> droppedTail o m h t four side R c.
Proof.
 intros k pairs j d h t i a left Room Test Band Data.
 assert (K:3<=k) by (unfold k;lia).
 destruct (stop_merge k j d four Test) as (En & Short). fold i t in En,Short.
 assert (Ei:a-2=i).
 { unfold a,h,mergeHead,i,mergeIndex. pose proof (lin3h07_shift.shift_pair o Q) as E. fold j pairs in E. unfold firstIndex in *. lia. }
 pose proof (proj1 En) as V2. destruct (enable_down k i t (t+1) K En ltac:(unfold t,mergeAge;destruct four;lia)) as (V1 & Cap).
 assert (Ex:lin3e92_inv.expOK i (2+t)) by (unfold lin3e92_crossz.valOK,lin3e92_inv.expOK in *;lia).
 pose proof (proj2 (lin3h96_stop.stop_price k i t K V2 (fun H=>Short (lin3e220_merge.band_wide _ _ _ (proj2 H))))) as P2.
 assert (Price:lin3xx5_lift.basePay k side four (lin3e701_range.deficit k i (2+t)) w).
 { destruct four.
   - destruct Band as (-> & B). pose proof Test as ((_ & Two & _) & Three & _).
     exact (conj (lin3ya5_lift.produced_gap k j d K Two Three) B).
   - exact (conj Band (lin3xu9_site.merge_window k i t K Ex En Short)). }
 destruct (lin3xx5_lift.base_read k side four i t K V2 left w R c Price Data)
   as (v & vs & g & p & rest & Rt & Bs & Bv & Rear & HB & Gap & Path).
 assert (Ea:2*h+4<=cntA m o /\ 1<=t).
 { clear -Room. unfold h,t,mergeAge,mergeHead,pairSkip,firstIndex in *. destruct four;repeat split;lia. }
 destruct Ea as (N & T).
 pose proof (lin3e20_asc.walk_ready (lin3r_round.ls left (lin3e9_inv.btoks (blocks k i t))) _ _ Rt HB (N.le_add_l 2 g)) as Back.
 replace (g+2-2)%N with g in Back by lia. rewrite Gap in Back.
 destruct (lin3xm9_tail.finish_merge o m (Lres m) h t v (lin3e20_zone.trailRuns (vs++[g]) Rt) _ N ltac:(fold a;rewrite Ei;exact Ex) ltac:(fold a;rewrite Ei;exact P2) ltac:(fold a;rewrite Ei;exact Cap) ltac:(unfold lin3e108_l1s.TrL,lin3e94_trunc.TrS;cbv zeta;fold a;rewrite Ei;exact (conj T (conj V1 (conj Cap eq_refl)))))
   as (os & dst & Run & End & Ser).
 exists v,vs,g,p. exists rest,Rt,os,dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Path Back) Run)|].
 exact (conj Bv (conj Rear (conj Ser End))).
Qed.
End lin3ya5_site.
