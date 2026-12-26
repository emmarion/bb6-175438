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
(* lin3ya5_lift: THE FOURTH MERGE FALLS INTO ITS SHORTER CHILD, the gap `produced` behind it.  X = 4^PK, A = the merge's deficit, b = the side the register will stand on (true: K1, false: KE).
   produced_sharp : produced >= 4096/15 X^2 cells (lin3w45_room.produced_room has 256 X^2).
   sideBand b     : 352 X < 15 A, and 15 A < 460 X (K1), < 400 X (KE), or 472 X < 15 A <= 480 X (either side; one more dropped marker).
   slot_dropsB    : the visit lin3xu9_visit.slot_visit, strips 0 and 1, the word paid from side b.
   No margin / rOK, no route, no level cap. *)
Theorem produced_sharp ka i t : (3<=ka)%nat -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat (produced ka i t).
Proof.
 intros K ((V & C) & Vh & _) (V4 & D4).
 pose proof (lin3e222_pair.computed_gap ka i t K (conj V C) (conj V4 D4)) as W. unfold lin3e222_guard.cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V. change (2+S t)%nat with (S (2+t)) in *.
 assert (X2:expOK (i+2) (S (2+t))) by (unfold expOK,valOK in *;lia).
 assert (X4:expOK (i+4) (S (2+t))) by (unfold expOK,valOK in *;lia).
 destruct (remT_range ka K (i+2) (S (2+t)) ltac:(lia) X2 C) as (R2 & _).
 destruct (remT_range ka K (i+4) (S (2+t)) ltac:(lia) X4 D4) as (R4 & _).
 pose proof (lin3w58_rest.gap_sharp ka K) as GS. cbv zeta in GS.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) in W by (unfold c;ring).
 unfold lin3e774_residue.scale. unfold RloN in R2,R4.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK ka)) ltac:(lia) ltac:(lia)) as A0. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (PK ka))) ltac:(lia) ltac:(lia)) as A1.
 assert (X0:0<=x) by lia. assert (Y0:0<=y) by lia. pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ A0) X0). lia.
Qed.
Definition quadGap ka w : Prop := 4096*(scale (PK ka)*scale (PK ka))<=15*Z.of_nat w /\ Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Theorem produced_gap ka i t : (3<=ka)%nat -> lin3e221_full.mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) -> quadGap ka (produced ka i t).
Proof.
 intros K M E. split;[exact (produced_sharp ka i t K M E)|]. destruct (lin3f14_gap.cycle_band ka i t K M E) as ((_ & U) & R). split;[|exact R].
 pose proof (lin3xu9_lift.upper_square ka K) as Up. rewrite (p4_eq (PK ka)) in U. fold (scale (PK ka)) in U.
 assert (0<=scale (PK ka)*scale (PK ka)) by (pose proof (scale_pos (PK ka));apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Definition sideBand (b:bool) (X c:Z) : Prop := 352*X<15*c<=480*X /\ (15*c<sideTop b*X \/ 472*X<15*c).
(* what stands behind the head hd: the markers vs, the gap g, the word paid from side b *)
Definition dropsRearB ka (b:bool) (vs:list N) (g:N) p rest (R Rr:list run) : Prop :=
 (p+length vs=2*PK ka+2)%nat /\ (P0K ka+1<=p)%nat /\ Forall (lin3e707_token.broad ka) vs /\ p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka) /\ lin3e105_skel.rN g=0%nat /\
 den R 0inf=lin3m2_ahalf.WOv (S p) *> [S0]^^rest *> den Rr 0inf /\ wordPriceB ka b p rest.
Theorem rear_side ka b vs g p rest R Rr : lin3xv3_num.dropsRearR ka vs g p rest R Rr -> dropsRearB ka b vs g p rest R Rr.
Proof. intros (A & B & C & D & E & F & G). exact (conj A (conj B (conj C (conj D (conj E (conj F (price_side ka b p rest G))))))). Qed.
Definition dropEndB ka b j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ dropsRearB ka b vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Theorem slot_dropsB ka b x a b0 e (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b0 -> sideBand b (scale P) (chargeAt P x) -> quadGap ka w ->
 src=pos P a b0 (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 exists j,(j<=1)%nat /\ dropEndB ka b j l Bs0 src R.
Proof.
 intros P K Mod Slot ((Lo & Hi) & Side) (W & Wh & W4) ->.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (proj1 Slot) as E0. pose proof Slot as [_ C]. pose proof (scale_pos P) as Xp.
 destruct (lin3xu9_lift.drops_h ka K) as [H2 H4]. fold P in H4.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 assert (St:exists j,(j<=1)%nat /\ onStrip P j x /\ (j=0%nat -> 15*chargeAt P x<=472*scale P)).
 { destruct (Z_le_gt_dec (15*chargeAt P x) (472*scale P)) as [A|A];[exists 0%nat|exists 1%nat];(split;[lia|]);(split;[|lia]);unfold onStrip,lowStart;cbn [raise];
   replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia. }
 destruct St as (j & J & Str & J0). exists j. split;[exact J|].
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
 { destruct j as [|j].
   - apply (bill_first ka b x ws q n T v w Fl T8);[|fold P;lia..|exact W]. fold P. destruct Side as [S|S];[exact S|specialize (J0 eq_refl);exfalso;lia].
   - exact (bill_later ka b x j ws q n T v w ltac:(fold P;lia) Str Fl T8 ltac:(fold P;lia) ltac:(fold P;lia) W). }
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). pose proof (lin3xu9_lift.upper_square ka K) as Up. fold P in Up.
 assert (W41:(4100<=w)%nat).
 { assert (1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia). fold P in W. lia. }
 destruct (drop_walkB ka b _ j ws q n T v w R ltac:(fold P;lia) ltac:(fold P;lia) Hn Nl ltac:(unfold lin3e774_residue.marginSize in Tn;lia) T8 Tm V6 Up ltac:(fold P;lia) ltac:(fold P;lia) Bl W41 Wh W4 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;lia|]. split;[exact Bh|]. split.
 { unfold dropsRearB. fold P. split;[lia|]. split;[lia|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|]. exact (Run (ls l Bs0)).
Qed.
Theorem base_dropsB ka b i t : (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t -> sideBand b (scale (PK ka)) (deficit ka i (2+t)) ->
 forall l w R,quadGap ka w -> exists j,(j<=1)%nat /\ dropEndB ka b j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data Bd l w R W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 change (sideBand b (scale P) (chargeAt P x)) in Bd. assert (F4:(4<=4096)%N) by lia.
 refine (slot_dropsB ka b x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 (btoks (blocks ka i t)) l w R _ K Mod (conj F4 C) Bd W _).
 unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity.
Qed.
