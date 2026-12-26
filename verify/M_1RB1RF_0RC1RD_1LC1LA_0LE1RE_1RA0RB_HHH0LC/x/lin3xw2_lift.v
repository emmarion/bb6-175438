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
From L3 Require lin3ya5_lift lin3xw2_room lin3xw2_route lin3xw2_quad lin3v08_short lin3e39_sz.
Local Notation sideBand := lin3ya5_lift.sideBand.
Local Notation quadGap := lin3ya5_lift.quadGap.
Local Notation rearAny := lin3xw2_quad.rearAny.
Local Notation unitB := lin3xw2_room.unitB.
Local Notation rungCuts := lin3xw2_room.rungCuts.
(* lin3xw2_lift: THE FOURTH MERGE'S SHORTER CHILD WHOSE WORD CANNOT BE PAID.  X = 4^PK, c = the merge's deficit, r = the cells behind the short word: r = (1024 - 32 c / X) X^2 + at most 1/150 X^2.
   produced_upper : the gap behind the merge is at most 40961/150 X^2 (with lin3ya5_lift.produced_sharp: 4096/15 X^2 up to 1/150).
   rungBand b     : c so that r lies between two neighbouring cuts of lin3xw2_room.rungCuts.   bandAny : enough room (sideBand) or a rung.
   base_any       : lin3ya5_lift.base_dropsB with the wider band.  No margin / rOK of its own, no route, no level cap. *)
Definition gapTight ka w : Prop := quadGap ka w /\ 150*Z.of_nat w<=40961*(scale (PK ka)*scale (PK ka)).
Theorem produced_upper ka i t : (3<=ka)%nat -> lin3e224_class.largeExp ka i t -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) -> enables ka (i+6) (S (S t)) ->
 valOKh ka (i+6) (2+S (S t)) -> 1048576<=2^lin3e83_law.pK ka -> 1000000*Z.of_nat (PK ka)<=scale (PK ka) ->
 150*Z.of_nat (produced ka i t)<=40961*(scale (PK ka)*scale (PK ka)).
Proof.
 intros K LE ((V & C) & Vh & _) (V4 & D4) E6 V6 Ha PX.
 pose proof (lin3e222_pair.computed_gap ka i t K (conj V C) (conj V4 D4)) as W. unfold lin3e222_guard.cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 pose proof (lin3w58_rest.gap_sharp ka K) as GS. cbv zeta in GS.
 destruct (lin3e308_factor.four_amounts ka i t K LE) as (A2 & A4 & A6 & _).
 apply (proj1 (lin3e787_stop.crossing_amount ka (i+6) (S (S t)) K V6)) in E6. rewrite A6 in E6.
 destruct (lin3w58_rest.rem_price ka (i+2) (S (2+t)) K ltac:(lia) X2) as (_ & Q2). destruct (lin3w58_rest.rem_price ka (i+4) (S (2+t)) K ltac:(lia) X4) as (_ & Q4). cbv zeta in Q2,Q4.
 change (lin3e83_law.Yq ka (i+2) (S (2+t))) with (lin3e308_gate.amount ka (i+2) (S t)) in Q2. change (lin3e83_law.Yq ka (i+4) (S (2+t))) with (lin3e308_gate.amount ka (i+4) (S t)) in Q4.
 rewrite A2 in Q2. rewrite A4 in Q4.
 assert (Xa:scale (PK ka)=16*(2^lin3e83_law.pK ka*2^lin3e83_law.pK ka*2^lin3e83_law.pK ka*2^lin3e83_law.pK ka)).
 { unfold lin3e774_residue.scale. change 16 with (2^4). change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by (unfold lin3e83_law.pK;lia). f_equal. unfold PK,lin3e83_law.pK. lia. }
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) in W by (unfold c;ring).
 fold (scale (PK ka)) in W,GS. set (X:=scale (PK ka)) in *. set (P:=Z.of_nat (PK ka)) in *. assert (P0:0<=P) by (unfold P;lia).
 set (m:=lin3e308_gate.amount ka i t) in *. set (a:=2^lin3e83_law.pK ka) in *. rewrite W. clear W.
 assert (a2:0<=a*a) by (apply Z.mul_nonneg_nonneg;lia). assert (a3:0<=a*a*a) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H3:a*a*a*(5*(1021*256*1021*m))<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:a*a*(5*(1021*256*1021*m))<=a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H4:a*a*a*1048576<=a*a*a*a) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (a*a*a*(5*(1021*256*1021*m))) with (5*1021*256*1021*(a*a*a*m)) in H3 by ring. replace (a*a*(5*(1021*256*1021*m))) with (5*1021*256*1021*(a*a*m)) in H2 by ring.
 replace (a*a*a*(1021*m)) with (1021*(a*a*a*m)) in Q2 by ring. replace (a*a*(1021*m)) with (1021*(a*a*m)) in Q2 by ring.
 replace (a*a*a*(256*1021*m)) with (256*1021*(a*a*a*m)) in Q4 by ring. replace (a*a*(256*1021*m)) with (256*1021*(a*a*m)) in Q4 by ring.
 assert (Xx:32600*x<=X) by lia. assert (Yy:y<=X) by lia.
 assert (XB:1000000<=X) by lia.
 clear Q2 Q4 H2 H3 H4 E6 A2 A4 A6 Xa a2 a3 Ha.
 assert (M1:X*(32600*x)<=X*X) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:1000000*P*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (M3:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (X*(32600*x)) with (32600*(X*x)) in M1 by ring. replace (1000000*P*X) with (1000000*(P*X)) in M2 by ring.
 generalize dependent (X*X). generalize dependent (X*x). generalize dependent (P*X). intros. lia.
Qed.
Definition rungBand (b:bool) (X c:Z) : Prop := 360*X<15*c<=472*X /\ exists lo hi,In (lo,hi) rungCuts /\ (409600-25*hi*unitB b+7)*X<=12800*c<=(409600-25*lo*unitB b-7)*X.
Definition bandAny b X c : Prop := sideBand b X c \/ rungBand b X c.
(* the cells behind the short word, both ways *)
Lemma rest_band XX X c w E sP (P r lo hi U:Z) : 1000000<=X -> XX=X*X -> 0<=P -> 1000000*P<=X -> 4096*XX<=15*w -> 150*w<=40961*XX -> 15*E=480*(X*c)-11520*XX+256*XX-76 ->
 sP=E+6*P+12 -> r=w-4-sP -> (409600-25*hi*U+7)*X<=12800*c<=(409600-25*lo*U-7)*X -> 25*lo*U*XX+4*XX<=400*r<=25*hi*U*XX-4*XX.
Proof.
 intros XB Ex P0 PX W1 W2 HE HS HR (C1 & C2).
 assert (M1:X*((409600-25*hi*U+7)*X)<=X*(12800*c)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (M2:X*(12800*c)<=X*((409600-25*lo*U-7)*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (X*((409600-25*hi*U+7)*X)) with (409607*XX-25*hi*U*XX) in M1 by (rewrite Ex;ring).
 replace (X*((409600-25*lo*U-7)*X)) with (409593*XX-25*lo*U*XX) in M2 by (rewrite Ex;ring).
 replace (X*(12800*c)) with (12800*(X*c)) in M1,M2 by ring.
 assert (B:1000000*X<=XX) by (rewrite Ex;apply Z.mul_le_mono_nonneg_r;lia).
 generalize dependent (25*hi*U*XX). generalize dependent (25*lo*U*XX). generalize dependent (X*c). clear C1 C2 Ex. intros. lia.
Qed.
Definition dropEndAny ka b j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ rearAny ka b vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Theorem slot_rung ka b x a b0 e (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b0 -> rungBand b (scale P) (chargeAt P x) -> gapTight ka w ->
 src=pos P a b0 (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 exists j,(j<=1)%nat /\ dropEndAny ka b j l Bs0 src R.
Proof.
 intros P K Mod Slot ((Lo & Hi0) & lo & hi & In0 & Bd) ((W & Wh & W4) & Wu) ->. assert (Hi:15*chargeAt P x<=480*scale P) by (pose proof (scale_pos P);lia).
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
 pose proof (rest_band (scale P*scale P) (scale P) (chargeAt P x) (Z.of_nat w) E sc (Z.of_nat P) (Z.of_nat w-4-sc) lo hi (unitB b) ltac:(lia) eq_refl ltac:(lia) PX W Wu Ex SF eq_refl Bd) as Rb.
 assert (Lo0:0<=lo) by (cbn [In lin3xw2_room.rungCuts] in In0;repeat destruct In0 as [In0|In0];try injection In0 as <- <-;try lia;destruct In0).
 assert (Sc2:sc<=Z.of_nat w-4).
 { destruct Rb as (Rb & _). assert (0<=25*lo*unitB b*(scale P*scale P)) by (apply Z.mul_nonneg_nonneg;[unfold lin3xw2_room.unitB;destruct b;lia|lia]). lia. }
 assert (M4:(rest mod 4=3)%nat).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod. unfold rest. rewrite Z2Nat.id by lia. change (Z.of_nat 4) with 4. change (Z.of_nat 3) with 3.
   pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D1. rewrite W4 in D1. pose proof (Z.div_mod E 4 ltac:(lia)) as D2. rewrite Em in D2.
   pose proof (lin3f14_gap.scale_four ka K) as P4. fold P in P4. pose proof (Nat.div_mod_eq P 4) as D3. rewrite P4 in D3. clear - SF D1 D2 D3. lia. }
 assert (Ro:lin3xw2_room.rungOK ka b rest).
 { apply lin3xw2_room.rung_bands;[exact K|exact M4|]. fold P. exists lo. exists hi. split;[exact In0|]. change (4^Z.of_nat P) with (scale P). unfold rest. rewrite Z2Nat.id by lia. exact Rb. }
 destruct (gap_range ka j P P T ltac:(fold P;lia) ltac:(fold P;unfold j;lia) ltac:(fold P;lia) ltac:(fold P;lia) ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm Up ltac:(fold P;lia) ltac:(fold P;lia)) as (G & G4).
 set (tk:=shortToken P P T) in *. set (g:=Z.to_N (tk-2)).
 set (Rt:=sRuns (WOv (P+P+3))++(S0,Z.to_N (Z.of_nat w-4-sc))::R).
 assert (P0p:0<p4 (P0K ka)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 assert (Vn:vs=[]) by (destruct vs;[reflexivity|exfalso;cbn [length] in Lv;unfold j in Lw;lia]).
 exists hd. exists vs. exists g. exists (2*PK ka+2)%nat. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;lia|]. split;[exact Bh|]. split.
 { right. split;[exact Vn|]. split;[reflexivity|]. unfold lin3xw2_route.rungRear. split;[unfold g;rewrite Z2N.id by lia;lia|]. split.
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
Theorem base_any ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t -> bandAny b (scale (PK ka)) (deficit ka i (2+t)) ->
 forall l w R,gapTight ka w -> exists j,(j<=1)%nat /\ dropEndAny ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data [Bd|Bd] l w R W.
 { destruct (lin3ya5_lift.base_dropsB ka b i t K V Data Bd l w R (proj1 W)) as (j & J & hd & vs & g & p & rest & Rt & Bs & A1 & A2 & A3 & A4 & A5).
   exists j. split;[exact J|]. exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists Bs. exact (conj A1 (conj A2 (conj A3 (conj (or_introl A4) A5)))). }
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 change (rungBand b (scale P) (chargeAt P x)) in Bd. assert (F4:(4<=4096)%N) by lia.
 refine (slot_rung ka b x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 (btoks (blocks ka i t)) l w R _ K Mod (conj F4 C) Bd W _).
 unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity.
Qed.
