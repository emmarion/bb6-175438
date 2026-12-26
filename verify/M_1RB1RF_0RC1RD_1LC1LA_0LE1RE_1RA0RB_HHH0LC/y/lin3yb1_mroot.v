(* lin3yb1_mroot (stage lin3yb1, by hand): A ROOT ROW THAT MISSES AT THE LEVEL'S OWN DATE C HAS A LAW, whatever C mod 4.  k = level N = 1 mod 4, k >= 9, x = rootX k, AP < x < toll, X = 4^P.
   miss_odd  : ROOT_miss_odd k  -> rootLawX N m (C+1) ((C+1)/2) Br (f,3).  Cases as lin3xx3_cover.miss_odd_ok8 (strips up to P - ff k, the fall, the lean fall); the thin sets between them are empty by the 2-adic congruence of lin3yb1_mnum, the last one (a single point) too.
   miss_even : ROOT_miss_even k -> the same (the lean visit from an even slot, every x).
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3e695_edge lin3e776_enough lin3h70_root lin3e38_sz lin3e38_lvl lin3e257_measured lin3e259_index lin3e725_tag lin3e772_index lin3e774_residue lin3h15_e504_hist lin3h17_e546_gate lin3h05_origin lin3h68_root lin3h92_meter lin3x03_mid lin3x10_root lin3x10_mergeroot lin3xe3_num lin3xe3_root lin3xx0_contact lin3xx0_root lin3xx3_num lin3xx3_fit lin3xx3_deep lin3xx3_cover lin3xv9_cover lin3e17_law lin3e83_law lin3xu2_core lin3xu2_seed lin3xu2_row lin3e775_seed lin3e664_prefix lin3ya7_roots lin3yb1_own lin3yb1_root lin3yb1_mnum lin3yb1_mslot lin3yb1_mway lin3yb1_mread lin3yb1_mlaw.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation charge := lin3e772_index.chargeAt.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation ff := lin3xx3_cover.ff.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Local Opaque lin3h68_root.rootDateL lastTurnL lin3e573_order.valueAt lin3e227_upper.tollL lin3e9_unit.AP upperP.
(* the window of lin3xx3_num.window_split holds a single point *)
Lemma window_gone (V:Z) (P f s:nat) (D u N:Z) : (0<=V)%Z -> (0<=u)%Z -> (u<=scale f)%Z -> (2^24*scale f<=2^V)%Z -> N=(3*D+38400*u+7860)%Z -> (2^V | N)%Z -> (2^V<=Z.abs N)%Z ->
 (8*scale (P-2*s)-160*scale f<D<8*scale (P-2*s)+160*scale f)%Z -> ((2^V<=8*scale (P-2*s))%Z -> D=(8*scale (P-2*s)-12800*u-2620)%Z -> False) -> False.
Proof.
 intros V0 U0 Uf Rm En Dv Far W Ex. pose proof (lin3e774_residue.scale_pos f) as F0.
 assert (Ys:(8*scale (P-2*s)=2^(2*Z.of_nat (P-2*s)+3))%Z) by (unfold lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by lia;rewrite Z.pow_add_r by lia;change (2^3)%Z with 8%Z;ring).
 rewrite Ys in W,Ex. change (2^24)%Z with 16777216%Z in Rm.
 destruct (lin3xx3_num.above_exact V (2*Z.of_nat (P-2*s)+3) D u (scale f) N V0 ltac:(lia) U0 ltac:(lia) En Dv Far W ltac:(lia)) as (Vs & De).
 apply Ex;[apply Z.pow_le_mono_r;lia|exact De].
Qed.
Section Miss.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation t := (rootT (level n)).
Local Notation P := (upperP (level n)).
Local Notation x := (lx (level n) (rootC (level n))).
Local Notation X := (scale P).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Definition lawful : Prop := exists Br f,lin3yb1_mlaw.rootLawX n m (S C) (S C/2) Br (f,3).
Lemma k7 : 7<=k. Proof. lia. Qed.
Lemma over : lin3h68_root.firstOverL true k C. Proof. exact (lin3yb1_own.own_over k k7). Qed.
Lemma big : 2*(8*k+64)<=C. Proof. exact (lin3yb1_own.own_big n z Kz K9). Qed.
Lemma c1 : 1<=C. Proof. pose proof big. lia. Qed.
Lemma cz : C=4*m+12+t /\ t<=3. Proof. exact (conj (lin3yb1_own.own_eq n z Kz K9) (proj2 (lin3yb1_own.own_date n z Kz K9))). Qed.
Lemma room_a : (16*Z.of_nat (C/2)+18<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3yb1_own.own_band n z Kz K9) as (_ & B2 & _ & _ & B5 & B6). change (lin3e83_law.pK k) with (Z.of_nat (P0K k)). pose proof (Nat.Div0.mul_div_le C 2) as H.
 revert B2 B5 B6 H. generalize (C/2) (P0K k) (4^(5+z)) C. clear. intros. lia.
Qed.
Lemma floor : lin3xx3_fit.floorOK P (ff k).
Proof. destruct (lin3yb1_mnum.lx_nums k C k7 over c1) as (Rg & _). exact (lin3xx3_cover.floor_ok k k7 (proj1 Rg)). Qed.
Lemma room_f : (2^24*scale (ff k)<=2^(16*Z.of_nat (C/2)) /\ 4^Z.of_nat k<=scale (ff k))%Z.
Proof.
 pose proof big as BC. pose proof (Nat.div_mod_eq C 2) as E. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as M. unfold lin3e774_residue.scale. rewrite lin3xx0_root.pow4_two by lia. split.
 - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold lin3xx3_cover.ff;lia.
 - rewrite lin3xx0_root.pow4_two by lia. apply Z.pow_le_mono_r;unfold lin3xx3_cover.ff;lia.
Qed.
Lemma mark_half : S C/2<=C. Proof. pose proof c1. pose proof (Nat.Div0.mul_div_le (S C) 2). lia. Qed.
Lemma dates : lin3x03_mid.cutDate m t=C. Proof. symmetry. exact (proj1 (lin3yb1_own.own_date n z Kz K9)). Qed.
(* THE LAW FROM A VISIT AND A READING *)
Theorem law_from G a b Br f gr : lin3x03_mid.cutRow n m t=(markerAt 2 C,G,a,b) -> lin3yb1_mway.visitAt n C G a b Br -> lin3yb1_mread.readAt P Br f gr -> 1<=gr<=4*P+13 ->
 (forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z) -> lawful.
Proof.
 intros Er Vi Rd Gr Pr. pose proof (lin3yb1_own.own_early n z Kz K9) as Er2. assert (Late:S C<lastTurnL k) by lia. exists Br,f.
 split;[exact (lin3x10_root.ready_any n C k7 over Late)|]. split;[lia|].
 split;[exact (lin3ya7_roots.tags_first n C (S C/2) k7 mark_half Pr)|].
 split;[|exact (lin3yb1_mlaw.foot_read n (S C) (S C/2) Br f gr (le_n _) Rd Gr)].
 pose proof (lin3yb1_mway.way_gen n m t G a b Br k7 (lin3yb1_own.own_depth n z Kz K9) (proj2 cz)) as W. cbv zeta in W. rewrite dates in W.
 exact (W over Late (fun q H=>lin3yb1_own.own_room n z Kz K9 K41 q (Nat.lt_le_incl _ _ H)) Er Vi).
Qed.
Lemma lim q : q<C -> @lin3h17_e546_gate.rootLimit true k q. Proof. exact (proj1 over q). Qed.
(* THE ODD DATE *)
Section Odd.
Hypothesis Odd : C mod 2=1.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma odd_row : exists g b,lin3x03_mid.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,Some g,b) /\ lin3yb1_mslot.oddSlot P (Some g) b /\ lin3e776_enough.enoughSlot P g.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D.
 assert (H:exists a b,lin3x03_mid.cutRow n m t=(markerAt 2 C,lin3e525_tick.sixGap P,a,b) /\ lin3yb1_mslot.oddSlot P a b).
 { assert (T13:t=1 \/ t=3) by lia. destruct T13 as [T1|T3];rewrite E.
   - rewrite T1. replace (4*m+12+1) with (4*m+13) by lia. destruct (lin3yb1_mslot.slot_one n m k7 (lin3yb1_own.own_depth n z Kz K9) (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption.
   - rewrite T3. replace (4*m+12+3) with (4*m+15) by lia. destruct (lin3yb1_mslot.slot_three n m k7 (fun q H=>lim q ltac:(lia))) as (a & b & R & S & _). exists a,b. split;assumption. }
 destruct H as (a & b & R & Sl). pose proof Sl as Sl'. destruct Sl' as [(g & Ea & _ & _ & En)|(v1 & v2 & gf & Ea & _ & _ & _ & _ & En)];rewrite Ea in R,Sl;eexists;exists b;exact (conj R (conj Sl En)).
Qed.
Lemma odd_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. pose proof (lin3x10_mergeroot.half_odd C Odd) as E. exact (proj2 (lin3x10_mergeroot.early_bounds n C k7 over Odd Pr j ltac:(rewrite <-E;exact J))).
Qed.
Theorem odd_law : lawful.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & Ch & M4 & X3 & X0). pose proof (lin3yb1_mnum.lx_res k C K over c1) as Res.
 pose proof floor as Fo. destruct room_f as (Rm & Uf). pose proof room_a as Ra. set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,lin3xx3_cover.ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (lin3e774_residue.scale_pos f) as F0. destruct odd_row as (g & b & Er & Sa & En).
 destruct (Z_le_gt_dec x (9*X)) as [H9|H9].
 - pose proof (lin3yb1_mway.past_slot k C K over c1 Pr H9) as Ps. pose proof (lin3yb1_mway.slot_past n C K over Odd Pr Ps) as Sl.
   destruct (Z_le_gt_dec (15*charge P x) (512*X)) as [H|H].
   + destruct (Z_le_gt_dec (15*charge P x*scale (P-f)) (512*X*scale (P-f)-40*X)) as [Hs|Hs].
     2:{ exfalso. pose proof (lin3yb1_mnum.lx_near k C K c1 Ra (40*scale f) ltac:(lia) ltac:(lia)) as Nr.
         assert (Sc:(X=scale f*scale (P-f))%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         rewrite Sc in Hs,H,Nr. set (c:=charge P x) in *. set (F:=scale f) in *. set (y:=scale (P-f)) in *.
         assert (L:((512*(F*y)-15*c)*y<(40*F)*y)%Z) by nia. apply Z.mul_lt_mono_pos_r in L;[|exact Q]. lia. }
     assert (E:S (S (P-f-1))=S (P-f)) by lia.
     assert (Hx:exists i,i<=P-f-1 /\ lin3xu2_core.onStrip P (S i) x).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P-f)) with (P-(P-f)) in R1 by lia.
         assert (Sc:(scale (P-(P-f))*scale (P-f)=scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (scale (P-f)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P-f))*scale (P-f)=160*(scale P*scale (P-f))-40*scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P-f)))%Z with (5*(3*lin3xu2_seed.raise P (S (P-f))))%Z by ring. rewrite R1. replace (5*(8*(4*scale P-scale (P-(P-f))))*scale (P-f))%Z with (160*(scale P*scale (P-f))-40*(scale (P-(P-f))*scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by lia. assert (J2:S i+f<=P) by lia.
     destruct (lin3yb1_mread.read_high k f x (Some g) b K Rg Ch M4 X3 X0 Res Fo Sa i Sl J1 J2 On) as (Rd & Gr).
     exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_high n C K over Odd Pr i g b J1 Ps On En) Rd Gr odd_prices).
   + assert (J:k+5+(P-f)<P) by lia. assert (J1:k+5+S (P-f-1)<P) by lia.
     assert (Dc:lin3xx3_deep.deepFall P f x \/ ~lin3xx3_deep.deepFall P f x).
     { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) x) as [ws [[[q n0] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * destruct (lin3yb1_mread.read_fall k f x (Some g) b K Rg Ch M4 X3 X0 Res Fo Sa Sl J (Z.gt_lt _ _ H) H9 Dy) as (Rd & Gr).
       pose proof (lin3yb1_mread.fall_numbers k f x K Rg M4 X0 Res Fo Sl J (Z.gt_lt _ _ H) H9 Dy) as Nm.
       refine (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_fall n C K over Odd Pr (P-f-1) g b J1 Ps (Z.gt_lt _ _ H) _) Rd Gr odd_prices).
       destruct (lin3xu2_core.cascadeH P (P-f-1) x) as [ws [[[q n0] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
     * exfalso. destruct Sl as (a1 & b1 & G1 & Sl). pose proof (lin3yb1_mread.fam_x k x K M4 Res) as Fam.
       destruct (lin3xx3_deep.deep_window P f (k+5) x a1 b1 G1 Fo Rg M4 ltac:(lia) J Fam Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn) as (s & Tl & Win).
       pose proof (lin3yb1_mnum.lx_far k C K c1 Ra) as Far. pose proof (lin3yb1_mnum.lx_two k C K c1 Ra) as Two. pose proof (lin3yb1_mnum.room_two k C K c1 Ra) as TR.
       pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu. set (Vv:=(16*Z.of_nat (C/2))%Z) in *.
       pose proof (lin3xx3_num.below_div Vv (Z.of_nat k) (Z.of_nat P) x ltac:(lia) ltac:(lia) Pu Two) as Dv.
       pose proof (lin3yb1_mnum.lx_exact k C K c1 Ra s) as Ex. fold Vv in Ex.
       unfold lin3e772_index.chargeAt in Far,Win,Ex. change (4^Z.of_nat P)%Z with (scale P) in Dv.
       set (D:=(15*(12*Z.of_nat P+16+4*x)-512*scale P)%Z) in *.
       assert (D0:(0<D)%Z) by (unfold lin3e772_index.chargeAt in H;unfold D;lia).
       destruct (lin3xx3_num.window_split P f s D Tl Win) as [(T2 & Lo & Hi)|(T2 & Sm)];[|lia].
       refine (window_gone Vv P f s D (4^Z.of_nat k) _ _ _ Uf Rm eq_refl Dv Far (conj Lo Hi) _);[exact (proj1 TR)|clear - K;lia|].
       intros Vs De. apply (Ex T2 Vs). unfold D in De. clear - De. lia.
 - assert (H:(x+8*Z.of_N (LpN f)<=tollL P)%Z).
   { pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
     pose proof (lin3yb1_mnum.lx_toll k C K over c1 Ra (8*Z.of_N (LpN f)) ltac:(lia) ltac:(lia) (proj2 Pr)) as Nt. lia. }
   pose proof (lin3yb1_mway.drop_any n C K over Odd Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
   assert (Lo:(867*X<=100*x)%Z) by lia.
   destruct (lin3yb1_mread.read_lean k f x (Some g) b K Rg Ch M4 X3 X0 Fo Sa _ Lo H Kb Dk) as (Rd & Gr).
   assert (Ov:(lin3xe3_num.overrun P x<=0)%Z).
   { unfold lin3xe3_num.overrun. rewrite lin3xe3_num.six_val. pose proof (lin3e38_sz.UK_R P Rg) as TE. assert (TE':tollL P=(8*Z.of_N (LpN P)-3*Z.of_nat P-4)%Z) by exact TE.
     pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *. lia. }
   exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_lean n C K over Odd Pr (Some g) b Ov) Rd Gr odd_prices).
Qed.
End Odd.
(* THE EVEN DATE *)
Section Even.
Hypothesis Ev : C mod 2=0.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma even_row : exists G b,lin3x03_mid.cutRow n m t=(markerAt 2 C,G,None,b) /\ lin3yb1_mslot.evenSlot P G b.
Proof.
 destruct cz as (E & T). pose proof (Nat.div_mod_eq C 2) as D. assert (T02:t=0 \/ t=2) by lia. destruct T02 as [T0|T2];rewrite E.
 - rewrite T0. replace (4*m+12+0) with (4*m+12) by lia. destruct (lin3yb1_mslot.slot_zero n m k7 (lin3yb1_own.own_depth n z Kz K9) (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
 - rewrite T2. replace (4*m+12+2) with (4*m+14) by lia. destruct (lin3yb1_mslot.slot_two n m k7 (fun q H=>lim q ltac:(lia))) as (G & b & R & S & _). exists G,b. split;assumption.
Qed.
Lemma even_prices : forall j,j<S C/2 -> (lin3e573_order.valueAt (d0 k) (r0 k) C j<=AP P)%Z.
Proof.
 intros j J. destruct (lin3h70_root.bottom_readyL true k k7) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2]. rewrite E2 in J.
 destruct (lin3e664_prefix.usable (d0 k) (r0 k) C V) as (Mw & _ & Bounds).
 assert (Eq:lin3e659_bound.wideMarker (d0 k) (r0 k) C=C/2).
 { destruct (lt_dec (lin3e659_bound.wideMarker (d0 k) (r0 k) C) (C/2)) as [H|H];[exfalso|lia].
   pose proof (proj1 (lin3e695_edge.first_iff (d0 k) (r0 k) C V Rap) (or_introl H)) as W. pose proof (proj2 Pr) as W2. unfold lin3yb1_mnum.lx in W2. rewrite E1 in W2.
   change (tollL P<=lin3e573_order.valueAt (d0 k) (r0 k) C (C/2))%Z in W. lia. }
 rewrite Eq in Bounds. exact (proj2 (Bounds j J)).
Qed.
Theorem even_law : lawful.
Proof.
 pose proof k7 as K. destruct (lin3yb1_mnum.lx_nums k C K over c1) as (Rg & _). pose proof floor as Fo. destruct room_f as (Rm & Uf). pose proof room_a as Ra. set (f:=ff k) in *.
 pose proof (lin3e774_residue.scale_pos f) as F0. destruct even_row as (G & b & Er & Sa).
 assert (H:(x+8*Z.of_N (LpN f)<=tollL P)%Z).
 { pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
   pose proof (lin3yb1_mnum.lx_toll k C K over c1 Ra (8*Z.of_N (LpN f)) ltac:(lia) ltac:(lia) (proj2 Pr)) as Nt. lia. }
 pose proof (lin3yb1_mway.drop_even n C K over c1 Pr) as (Kb & Dk & _). change (dP (d0 k)) with P in Kb,Dk.
 destruct (lin3yb1_mread.read_even k f x G b _ K Rg Fo Sa (proj1 Pr) H Kb Dk) as (Rd & Gr).
 exact (law_from _ _ _ _ _ _ Er (lin3yb1_mway.visit_even n C K over Ev c1 Pr G b (proj1 Sa) (proj1 (proj2 Sa))) Rd Gr even_prices).
Qed.
End Even.
Theorem miss_odd : lin3yb1_root.ROOT_miss_odd k -> lawful.
Proof. intros (O & _ & Pr). exact (odd_law O Pr). Qed.
Theorem miss_even : lin3yb1_root.ROOT_miss_even k -> lawful.
Proof. intros (E & Pr & _). exact (even_law E Pr). Qed.
End Miss.
