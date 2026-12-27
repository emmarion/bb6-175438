From L3 Require Import b2_to_e25_far2 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget
 e307_to_xi2_seed e30_to_e40_chk e343_to_e695_law e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e565_to_exv_law
 e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e708_to_x04_series e714_to_x04_gap e742_to_v05_band e772_to_xu8_three
 ex4_to_xf1_pass ex7_to_ya4_car2 exv_to_yb1_paid f17_to_h93_rows f29_to_v23_size i04_to_v06_grow v19_to_w37_seed x48_to_xt6_reg xi2_to_xt2_prod
 xq3_to_ya4_car3 xs7_to_xw4_visit.
From BusyCoq Require BB62 TM.
From L3 Require lin3w11_size lin3e705_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3e221_loop lin3e41_tow lin3e35_kap lin3e27_geo.
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
(* The child's head over the root row and row two, for any stop, any root row, any row two.
   head_two  : the pass over the older pairs (lin3ya4_rear0.RearRead), then the root row (date u = C or C+1, any marker m; y rises by lo1..hi1), then row two (y rises by lo2..gr): lin3ya4_car0.HeadS with any slack sl that the sums leave.
   head_none : slack 0 is lin3w37_chain.childHeadX.   cross_two : the crossing, from the entry of row two and the root's law.
   room_first, room_grow : what a row two walked once needs of room. *)
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation upperP := lin3e223_place.upperP.
Local Notation limit := lin3e714_train.limit.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate.
Definition overT k u mr (B:list run->list run) (F:list run->list run) (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop :=
 fun U => TD (lin3ya4_rear0.rearOf k u mr (B (F U))).
Lemma head_none n TD hh rc cb mg fr : lin3ya4_car0.HeadS none none 0 n TD hh rc cb mg fr -> lin3w37_chain.childHeadX none none n TD hh rc cb mg fr.
Proof.
 intros H U h a t g R Fb Td Pay. destruct (H U h a t g R Fb Td Pay) as (e & y & o & l & R1 & R2 & R3 & (W1 & W2) & W3 & D). exists e,y,o,l.
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. rewrite Nat.sub_0_r in W2. rewrite Nat.add_0_r in W3. exact (conj (conj W1 W2) (conj W3 D)).
Qed.
Theorem cross_two n (F G:list run->list run) (TD:lin3x48_gstop.tdT) :
 (forall U c,lin3e729_inner.beforeTwo n U c -> exists root,c -[tm]->+ root /\ lin3xi2_seed.atRootB n (F U) root) ->
 (forall U root,lin3xi2_seed.atRootB n (F U) root -> exists edge,root -[tm]->+ edge /\ lin3xs4_stop.siteR n (G U) edge) ->
 lin3ya4_rear0.RearLaw n TD -> lin3ya4_gen.SiteG n (fun U=>TD (G U)).
Proof.
 intros In Ro Law U c Bt. destruct (In U c Bt) as (root & R1 & At). destruct (Ro U root At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Local Notation rR := lin3xu0_row.rR.
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Theorem head_two u mr lo lo1 hi1 lo2 gr sl (BF F:list run->list run) f mg fr3 (TD:lin3x48_gstop.tdT) hh cb :
 (u=C /\ lo=0) \/ (u=S C /\ lo=P+3) -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u mr hh cb -> C+4<=lastTurn k ->
 (forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3f27_link.frontAt 19 P lin3f27_link.FE y e ->
  exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3f27_link.frontAt 21 (Pnx P) f y' e' /\ y+lo1<=y'<=y+hi1 /\ den (BF U) 0inf=obj (den (F U) 0inf)) ->
 lin3f10_guard.rOK mg ->
 (forall U y e,Pnx P+37+lo1<=y -> y+8*P+40<=limit P+hi1 -> lin3f27_link.frontAt 21 (Pnx P) f y e ->
  exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3f27_link.frontAt mg (Pnx (Pnx P)) fr3 y' e' /\ y+lo2<=y'<=y+gr /\ den (F U) 0inf=obj (den U 0inf)) ->
 lo<=lo1+lo2 -> hi1+gr+sl<=lo+6*P+28+finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P ->
 lin3ya4_car0.HeadS none none sl n (fun U=>TD (lin3ya4_rear0.rearOf k u mr (BF U))) hh (6*P+18) cb mg fr3.
Proof.
 intros Ul C0 Pass Cq3 Bot Mg Two Lo Hi. assert (K:7<=k) by (clear -Kz;lia).
 unfold lin3ya4_car0.HeadS. cbv zeta. set (q:=lastTurn k) in *. intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold ut in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by (clear -Ls Ul;lia).
 assert (ES:S (q-C)*(P+3)=S (q-u)*(P+3)+lo) by (destruct Ul as [(-> & ->)|(-> & ->)];[lia|replace (S (q-C)) with (S (S (q-S C))) by (clear -Cq3;lia);ring]).
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(clear -K;lia))) as F976. change (976<=P) in F976.
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-u)*(P+3)) by (apply Nat.mul_le_mono_r;clear -Ul Cq3;lia).
 assert (Y4:Pnx P+37<=y) by (clear -Low E4 EP F976 C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. lia. }
 destruct (Bot U y e ltac:(clear -Y4;lia) Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2).
 destruct (Two U y2 e2 ltac:(clear -Y4 Wy;lia) ltac:(clear -Yhi Wy;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
 assert (Lp:lo<=P+3) by (clear -Ul;lia).
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact Mg|]. split;[exact M3|]. split.
 { unfold lin3v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3 ES Lo;lia]|clear -Wy Yhi W3 Hi Lp;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up Wy W3 ES Hi;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Lemma final_low : finalK k+4<=P /\ 976<=P.
Proof.
 assert (K:7<=k) by (clear -Kz;lia). pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(clear -K;lia))) as F976. change (976<=P) in F976. split;[|exact F976].
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (C12:4*finalK k<=C) by (unfold lin3e668_law.finalCall;pose proof (Nat.div_mod_eq (C-12) 4) as Dv;lia).
 pose proof (lin3f16_older.last_small k) as Ls. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia). lia.
Qed.
(* a row two walked once, from the exit of the root row *)
Lemma room_first y : rU k 0+5<=rM k 0 -> y+4*P+27<=limit P -> y+(rM k 0-S (rU k 0))*(Pnx P+3)+2*rM k 0+4*Pnx P+17<=limit (Pnx P) /\ 4*(Pnx P+3)<=(rM k 0-S (rU k 0))*(Pnx P+3).
Proof.
 intros Far Yhi. destruct final_low as (MP & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). split;[|apply Nat.mul_le_mono_r;clear -Far;lia].
 change (rM k 0) with (S (finalK k)). pose proof (Nat.mul_le_mono_r (S (finalK k)-S (rU k 0)) P (Pnx P+3) ltac:(clear -MP;lia)) as M2. unfold lin3e714_train.limit in *. rewrite !Nat.pow_2_r in *. rewrite E2 in *. clear -M2 MP F976 Yhi. nia.
Qed.
Lemma room_grow : rU k 0+5<=rM k 0 -> let g:=lin3f27_link.rowGrow (rD k 0) (rR k 0) (rU k 0) (rM k 0) in
 g<=finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+10 /\ g<=(rM k 0-S (rU k 0))*(Pnx P+3)+2*rM k 0+4*Pnx P+13.
Proof.
 intro Far. cbv zeta. pose proof (lin3w11_size.wide_half (rD k 0) (rR k 0) (finalK k)) as Wm. unfold lin3f27_link.rowGrow. change (dP (rD k 0)) with (Pnx P). change (rU k 0) with x in *. change (rM k 0) with (S (finalK k)) in *.
 replace (S (finalK k)-x) with (S (finalK k-x)) by (clear -Far;lia). replace (S (finalK k)-S x) with (finalK k-x) by (clear;lia). cbn [lin3e716_iter.savedCount]. replace (x+(finalK k-x)) with (finalK k) by (clear -Far;lia).
 pose proof (Nat.Div0.div_le_upper_bound (finalK k) 2 (finalK k) ltac:(clear;lia)). pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(clear;lia)). clear -Wm H H0 Far. split;lia.
Qed.
End Head.
