From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d28_dd lin3d40_bridge lin3e0_fastphi lin3e17_law lin3e17_ret lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e213_train lin3e216_room lin3e221_blocks lin3e223_place lin3e223_token lin3e35_cst lin3e35_hcr lin3e35_kap lin3e35_wok lin3e37_lean lin3e38_sz lin3e39_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e772_index lin3e774_clock lin3e774_residue lin3e774_switch lin3e775_base lin3e775_bill lin3e775_budget lin3e775_drop lin3e775_seed lin3e775_walk lin3e83_law lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3f14_gap lin3m2_ahalf lin3r_round lin3r_rules lin3s7_blk lin3v04_base lin3v04_land lin3v04_res lin3v04_short.
From L3 Require lin3e16_turn lin3r13_psi lin3e775_clock lin3e775_child lin3e775_finish lin3e775_fit lin3e775_room lin3e775_short lin3e775_contact lin3e707_token lin3e103_asc lin3v08_short lin3v04_res lin3v04_short.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
Local Notation ChSz := lin3e39_sz.ChSz.
From L3 Require Import lin3e775_clock lin3e775_finish.
Local Notation marginSize := lin3e774_residue.marginSize.
From L3 Require Import lin3xh4_merge lin3xt9_core.
From L3 Require Import lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall lin3xu2_core.
From L3 Require Import lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price.
From L3 Require lin3xu9_route lin3e707_token lin3e9_ret lin3e37_lean.
From L3 Require lin3xu9_lift lin3v04_band lin3e134_tok.
From L3 Require lin3w45_room lin3w59_price lin3w58_rest lin3e222_pair lin3e222_guard lin3e221_full lin3v07_zero lin3e126_foldz.
From L3 Require Import lin3ya5_price.
Local Notation produced := lin3e222_pair.produced.
From L3 Require Import lin3e92_crossz lin3e221_blocks lin3e92_inv.
From L3 Require Import lin3xv3_price.
From L3 Require lin3w58_rest lin3e308_factor lin3e308_gate lin3e787_stop lin3e224_class.
From L3 Require lin3xw2_lift lin3xx5_room lin3xx5_route lin3xx5_quad lin3ya5_lift lin3xw2_room lin3xw2_route lin3xw2_quad lin3v08_short lin3e39_sz.
Local Notation sideBand := lin3ya5_lift.sideBand.
Local Notation quadGap := lin3ya5_lift.quadGap.
Local Notation rearAny := lin3xw2_quad.rearAny.
Local Notation unitB := lin3xw2_room.unitB.
Local Notation rungCuts := lin3xw2_room.rungCuts.
Local Notation gapTight := lin3xw2_lift.gapTight.
(* lin3xx5_lift: THE FOURTH MERGE'S SHORTER CHILD WITH THE EXACT GAP.  lin3xw2_lift.base_any reads the gap only up to 1/150 X^2; here the hypothesis is on the exact pair (c, w).
   slot_rungm : the word on a rung with the margin rungMarg (lin3xx5_room.rungOKm).   slot_billm : the word paid from side b, from billN (no band on c).
   base_exact : exactOK b c w for the merge's deficit c and any gap w (gapTight): the drop ends, the rear is lin3xx5_quad.rearAnym.
   No margin / rOK of its own, no route, no level cap. *)
(* THE GAP BEHIND THE MERGE, EXACTLY: X = 4^PK, c = the merge's deficit, w = the gap; 15 E = 480 X c - 11264 X^2 - 76 is the short word's even value (lin3xu3_num.even_form at the lowest start).
   billN : E + 8 L_b + 12 + 4^P0K <= w: the word is paid from side b (lin3ya5_price.billB at n = P).
   rungNx: r = w - 16 - 6 PK - E is on a rung of the ladder with margin rungMarg (lin3xx5_room.rungNm).
   exactOK: 352 X < 15 c <= 480 X and: lin3ya5_lift.sideBand, or billN, or rungNx. *)
Definition rungN15 ka c w (r:Z) : Prop := let X:=scale (PK ka) in 15*r=15*Z.of_nat w-15*(6*Z.of_nat (PK ka)+16)-(480*(X*c)-11264*(X*X)-76).
Definition rungNx ka b c w : Prop := exists r,rungN15 ka c w r /\ 0<=r /\ lin3xx5_room.rungNm ka b r.
Definition billN ka (b:bool) c (w:nat) : Prop := let X:=scale (PK ka) in
 480*(X*c)-11264*(X*X)-76+40*(16*lin3xw2_room.unitB b*(X*X)-1)+15*(12+p4 (P0K ka))<=15*Z.of_nat w.
Definition exactOK ka b c w : Prop := let X:=scale (PK ka) in 352*X<15*c<=480*X /\ (15*c<sideTop b*X \/ 472*X<15*c \/ billN ka b c w \/ rungNx ka b c w).
Definition dropEndAnym ka b j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ lin3xx5_quad.rearAnym ka b vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Theorem slot_rungm ka b x a b0 e (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b0 -> 360*scale P<15*chargeAt P x<=472*scale P -> rungNx ka b (chargeAt P x) w -> gapTight ka w ->
 src=pos P a b0 (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 exists j,(j<=1)%nat /\ dropEndAnym ka b j l Bs0 src R.
Proof.
 intros P K Mod Slot (Lo & Hi0) (r & Er & R0 & Rn) ((W & Wh & W4) & Wu) ->. assert (Hi:15*chargeAt P x<=480*scale P) by (pose proof (scale_pos P);lia).
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (proj1 Slot) as E0. pose proof Slot as [_ C]. pose proof (scale_pos P) as Xp.
 destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 exists 0%nat. split;[lia|]. set (j:=0%nat).
 assert (Str:onStrip P j x) by (unfold j,onStrip,lowStart;cbn [raise];replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia).
 assert (J:(j<=1)%nat) by (unfold j;lia).
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;lia).
 assert (Jp:(P0K ka+1<=P-j)%nat) by lia.
 pose proof (scale_mono (P0K ka) (P-j) ltac:(lia)) as Lm. pose proof (LpN_Z (P-j)) as Lz. fold (scale (S (P-j))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:(lia)) as Lm2. pose proof (LpN_lin (P-j)) as Lp5.
 assert (B1:p4 (P0K ka)+2<=6*Z.of_N (LpN (P-j))+2) by lia.
 assert (B2:p4 (P0K ka)+2<=KR P-3*x+6) by lia.
 assert (B3:KR P-3*x+6+3*scale P<=64*p4 P).
 { rewrite Ep. pose proof (raise_nonneg j P). destruct Str as [Top _]. unfold lowStart,chargeAt in Top. lia. }
 assert (B4:6*Z.of_N (LpN P)+2+3*scale P<=64*p4 P) by (rewrite Ep;lia).
 pose proof (slot_visit goodE res_goodE P h x a b0 e j (p4 (P0K ka)+2) (64*p4 P) Rg H2 ltac:(lia) (lin3xu9_lift.fam_base ka x K Mod) Slot Str
   B1 B2 B3 B4) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk) & Hd).
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & Eq). pose proof (lin3xu9_lift.upper_square ka K) as Up. fold P in Up.
 assert (NT:n=P /\ T=lowStart P x).
 { unfold j,priceSeek in Eq. rewrite lowered_seed in Eq. cbn [raise] in Eq. rewrite Z.add_0_r in Eq.
   assert (A:lowStart P x<0) by (unfold lowStart;lia). rewrite (seek_neg P _ _ A) in Eq. cbn [fst] in Eq. injection Eq as -> ->. split;reflexivity. }
 destruct NT as (-> & ET). assert (Eq0:q=P) by (unfold j in Sum;lia). subst q.
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (W41:(4100<=w)%nat) by (fold P in W;lia).
 assert (PX:1000000*Z.of_nat P<=scale P).
 { change (scale P) with (4^Z.of_nat P). rewrite <-p4_eq. pose proof (lin3e123_tg.pow4_grow P ltac:(lia)) as Gw. rewrite p4_eq in *. revert Gw. clear -Big. intro Gw.
   assert (F:(Z.of_nat P+2)*1<=(Z.of_nat P+2)^4).
   { replace ((Z.of_nat P+2)^4) with ((Z.of_nat P+2)*((Z.of_nat P+2)*(Z.of_nat P+2)*(Z.of_nat P+2))) by ring. apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.lt_pred_le. apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia. }
   change (2^43) with 8796093022208 in Gw. lia. }
 assert (HC:lin3e39_sz.ChSz P) by exact (lin3e39_sz.chP ka K).
 pose proof (lin3v08_short.short_cost_form P T HC) as SF.
 pose proof (even_form P P T ltac:(lia)) as Ef. pose proof (even_mod4 P P T) as Em.
 destruct Ch as (i0 & m0 & Bi & Ru). pose proof (cost_pos _ _ _ _ _ Bi) as Sc.
 set (sc:=shortCost P P T) in *. set (E:=shortE P P T) in *.
 assert (Ex:15*E=480*(scale P*chargeAt P x)-11520*(scale P*scale P)+256*(scale P*scale P)-76).
 { rewrite Ef,ET. unfold lowStart. ring. }
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)).
 assert (Rr:r=Z.of_nat w-4-sc) by (unfold rungN15 in Er;cbv zeta in Er;fold P in Er;lia). subst r.
 assert (Sc2:sc<=Z.of_nat w-4) by lia.
 assert (M4:(rest mod 4=3)%nat).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod. unfold rest. rewrite Z2Nat.id by lia. change (Z.of_nat 4) with 4. change (Z.of_nat 3) with 3.
   pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D1. rewrite W4 in D1. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   pose proof (lin3f14_gap.scale_four ka K) as P4. fold P in P4. pose proof (Nat.div_mod_eq P 4) as D3. rewrite P4 in D3. clear - SF D1 D2 D3. lia. }
 assert (Ro:lin3xx5_room.rungOKm ka b rest) by (split;[exact M4|unfold rest;rewrite Z2Nat.id by lia;exact Rn]).
 destruct (gap_range ka j P P T ltac:(fold P;lia) ltac:(fold P;unfold j;lia) ltac:(fold P;lia) ltac:(fold P;lia) ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm Up ltac:(fold P;lia) ltac:(fold P;lia)) as (G & G4).
 set (tk:=shortToken P P T) in *. set (g:=Z.to_N (tk-2)).
 set (Rt:=sRuns (WOv (P+P+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 assert (P0p:0<p4 (P0K ka)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 assert (Vn:vs=[]) by (destruct vs;[reflexivity|exfalso;cbn [length] in Lv;unfold j in Lw;lia]).
 exists hd. exists vs. exists g. exists (2*PK ka+2)%nat. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;lia|]. split;[exact Bh|]. split.
 { right. split;[exact Vn|]. split;[reflexivity|]. unfold lin3xx5_route.rungRearm. split;[unfold g;rewrite Z2N.id by lia;lia|]. split.
   - unfold g. apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4.
     pose proof (Z.div_mod tk 4 ltac:(lia)) as D. rewrite G4 in D. replace (tk-2) with (tk/4*4) by lia. apply Z.mod_mul. lia.
   - split;[|exact Ro]. unfold Rt. rewrite sRuns_den,lin3d40_bridge.den_cons1. fold P. replace (2*P+3)%nat with (P+P+3)%nat by lia. unfold rest. rewrite Z_N_nat. reflexivity. }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|].
 destruct (short_walk P P T v i0 m0 (N.of_nat w) (leftOf ws) (ls l Bs0) R Bi ltac:(lia) V6 ltac:(rewrite nat_N_Z;exact Sc2)) as [_ Sw].
 specialize (Ru (N.of_nat w) (ls l Bs0) (den R 0inf) ltac:(lia)). rewrite Nat2N.id in Ru.
 refine (progress_trans _ _ _ _ Ru _). fold tk sc in Sw. rewrite nat_N_Z in Sw. unfold g.
 replace (Z.to_N (tk-2)+2)%N with (Z.to_N tk) by lia. exact Sw.
Qed.
Theorem slot_billm ka b x a b0 e (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b0 -> sideTop b*scale P<=15*chargeAt P x<=472*scale P -> billN ka b (chargeAt P x) w -> quadGap ka w ->
 src=pos P a b0 (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 exists j,(j<=1)%nat /\ dropEndAnym ka b j l Bs0 src R.
Proof.
 intros P K Mod Slot (Lo0 & Hi) Bn (W & Wh & W4) ->. assert (Lo:360*scale P<15*chargeAt P x) by (pose proof (scale_pos P);unfold sideTop in Lo0;destruct b;lia).
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (proj1 Slot) as E0. pose proof Slot as [_ C]. pose proof (scale_pos P) as Xp.
 destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 exists 0%nat. split;[lia|]. set (j:=0%nat).
 assert (Str:onStrip P j x) by (unfold j,onStrip,lowStart;cbn [raise];replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia).
 assert (J:(j<=1)%nat) by (unfold j;lia).
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;lia).
 assert (Jp:(P0K ka+1<=P-j)%nat) by lia.
 pose proof (scale_mono (P0K ka) (P-j) ltac:(lia)) as Lm. pose proof (LpN_Z (P-j)) as Lz. fold (scale (S (P-j))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:(lia)) as Lm2. pose proof (LpN_lin (P-j)) as Lp5.
 assert (B1:p4 (P0K ka)+2<=6*Z.of_N (LpN (P-j))+2) by lia.
 assert (B2:p4 (P0K ka)+2<=KR P-3*x+6) by lia.
 assert (B3:KR P-3*x+6+3*scale P<=64*p4 P).
 { rewrite Ep. pose proof (raise_nonneg j P). destruct Str as [Top _]. unfold lowStart,chargeAt in Top. lia. }
 assert (B4:6*Z.of_N (LpN P)+2+3*scale P<=64*p4 P) by (rewrite Ep;lia).
 pose proof (slot_visit goodE res_goodE P h x a b0 e j (p4 (P0K ka)+2) (64*p4 P) Rg H2 ltac:(lia) (lin3xu9_lift.fam_base ka x K Mod) Slot Str
   B1 B2 B3 B4) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk) & Hd).
 assert (Bl:billB ka b q n T w).
 { pose proof Fl as (_ & _ & _ & _ & Sum0 & _ & Eq).
   assert (NT:n=P /\ T=lowStart P x).
   { unfold j,priceSeek in Eq. rewrite lowered_seed in Eq. cbn [raise] in Eq. rewrite Z.add_0_r in Eq.
     assert (A:lowStart P x<0) by (unfold lowStart;lia). rewrite (seek_neg P _ _ A) in Eq. cbn [fst] in Eq. injection Eq as -> ->. split;reflexivity. }
   destruct NT as (En & ET). assert (Eq0:q=P) by (unfold j in Sum0;lia). subst q n.
   pose proof (even_form P P T ltac:(lia)) as Ef.
   unfold billB. cbv zeta.
   set (L:=Z.of_N (LpN (if b then P+P+2-1 else P+P+2)%nat)).
   assert (HL:3*L=(if b then 16 else 64)*(scale P*scale P)-1).
   { unfold L. rewrite LpN_Z. fold (scale (S (if b then P+P+2-1 else P+P+2)%nat)). destruct b.
     - replace (S (P+P+2-1)) with (2+(P+P))%nat by lia. rewrite !scale_add. change (scale 2) with 16. lia.
     - replace (S (P+P+2)) with (3+(P+P))%nat by lia. rewrite !scale_add. change (scale 3) with 64. lia. }
   unfold billN in Bn. cbv zeta in Bn. fold P in Bn. rewrite ET in Ef|-*. unfold lowStart in Ef|-*. unfold lin3xw2_room.unitB in Bn.
   set (XX:=scale P*scale P) in *.
   assert (Ex:15*shortE P P (24*scale P-chargeAt P x)=480*(scale P*chargeAt P x)-11520*XX+256*XX-76) by (rewrite Ef;unfold XX;ring).
   clear Ef. destruct b;cbv iota in HL,Bn;lia. }
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). pose proof (lin3xu9_lift.upper_square ka K) as Up. fold P in Up.
 assert (W41:(4100<=w)%nat).
 { assert (1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia). fold P in W. lia. }
 destruct (drop_walkB ka b _ j ws q n T v w R ltac:(fold P;lia) ltac:(fold P;lia) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm V6 Up ltac:(fold P;lia) ltac:(fold P;lia) Bl W41 Wh W4 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;lia|]. split;[exact Bh|]. split.
 { left. unfold lin3ya5_lift.dropsRearB. fold P. split;[lia|]. split;[lia|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|]. exact (Run (ls l Bs0)).
Qed.
Theorem base_exact ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 forall l w R,gapTight ka w -> exactOK ka b (deficit ka i (2+t)) w ->
 exists j,(j<=1)%nat /\ dropEndAnym ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data l w R W (Bd & Cs).
 assert (Sd:sideBand b (scale (PK ka)) (deficit ka i (2+t)) \/ (sideTop b*scale (PK ka)<=15*deficit ka i (2+t)<=472*scale (PK ka) /\ (billN ka b (deficit ka i (2+t)) w \/ rungNx ka b (deficit ka i (2+t)) w))).
 { destruct (Z_lt_le_dec (15*deficit ka i (2+t)) (sideTop b*scale (PK ka))) as [S|S];[left;split;[exact Bd|left;exact S]|].
   destruct (Z_lt_le_dec (472*scale (PK ka)) (15*deficit ka i (2+t))) as [S2|S2];[left;split;[exact Bd|right;exact S2]|].
   right. split;[lia|]. destruct Cs as [C|[C|C]];[lia|lia|exact C]. }
 destruct Sd as [Sd|(Rg & Cs2)].
 { destruct (lin3ya5_lift.base_dropsB ka b i t K V Data Sd l w R (proj1 W)) as (j & J & hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists j. split;[exact J|]. exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))). }
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 change (deficit ka i (2+t)) with (chargeAt P x) in Rg,Cs2. assert (F4:(4<=4096)%N) by lia.
 assert (Src:before_merge ka i t w l (den R 0inf)=pos P (exS P (Z.to_N x)) (exN P (Z.to_N x)) (sixGap P-4) P (ls l (btoks (blocks ka i t))) (Dd *> [S0]^^w *> den R 0inf)).
 { unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity. }
 destruct Cs2 as [Bn|Rn].
 - exact (slot_billm ka b x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 (btoks (blocks ka i t)) l w R _ K Mod (conj F4 C) Rg Bn (proj1 W) Src).
 - assert (Lo:360*scale P<15*chargeAt P x<=472*scale P) by (pose proof (scale_pos P);unfold sideTop in Rg;destruct b;lia).
   exact (slot_rungm ka b x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 (btoks (blocks ka i t)) l w R _ K Mod (conj F4 C) Lo Rn W Src).
Qed.
