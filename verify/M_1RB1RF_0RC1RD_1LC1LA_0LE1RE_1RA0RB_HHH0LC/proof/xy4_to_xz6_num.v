(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import d0_to_e18_cycle e126_to_e402_gate e15_to_e17_bval e221_to_e308_gate e225_to_e226_exit e270_to_e615_leaf e318_to_i23_rows
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e556_to_i44_tape e702_to_xd9_head
 e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e9_to_e16_pi exi_to_xx3_fit f80_to_xv9_deep w58_to_xw2_room xe2_to_xy4_adic.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xz0_cell.
(* The price at any marker of any row, including the root (j = 0).
   The starting mass is arbitrary. Only u-i growth steps are needed. *)
Import lin3e41_tow lin3e573_order.
Local Open Scope nat_scope.
Theorem row_adic k j d r u i a V : (6<=k)%nat -> lin3e41_tow.LvD d -> dlam d=lin3e39_inst.lamT j -> dkap d=lin3e39_inst.kapT k j -> (i<=u)%nat -> (0<=V<=16*a)%Z -> (16*a<=lin3e83_law.pK k)%Z -> (V<=16*2^Z.of_nat j*Z.of_nat (u-i))%Z ->
 (2^V | valueAt d r u i-lin3e39_inst.cT k j)%Z.
Proof.
 intros K D El Ek I (V0 & Va) Ra Vl. set (v:=valueAt d r u i).
 pose proof (lin3e573_order.mass_mark d r u i D I) as M. fold v in M. unfold lin3e573_order.capital,lin3e27_geo.vL in M. rewrite El,Ek in M. unfold lin3e555_order.gainAt in M.
 assert (Dv:(2^V | (lin3e39_inst.lamT j-1)*v+lin3e39_inst.kapT k j)%Z).
 { rewrite M. apply Z.divide_mul_l,Z.divide_mul_r. destruct (lin3xy4_adic.lam_two j) as (q & E). rewrite E,Z.pow_mul_l,<-Z.pow_mul_r by (try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(clear - V0 Vl;lia)).
   apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. clear - V0 Vl;lia. }
 assert (Dc:(2^V | lin3e39_inst.kapT k j+(lin3e39_inst.lamT j-1)*lin3e39_inst.cT k j)%Z) by (apply (Z.divide_trans _ (2^(16*a)));[apply lin3ex5_tie.pow2_div;lia|exact (lin3xy4_adic.fixed_all k a K ltac:(lia) Ra j)]).
 apply (Znumtheory.Gauss _ (lin3e39_inst.lamT j-1));[|apply lin3xx0_root.odd_rel;[lia|apply lin3xy4_adic.lam_even]].
 revert Dv Dc. clear. generalize (lin3e39_inst.lamT j) (lin3e39_inst.kapT k j) (lin3e39_inst.cT k j) v. intros l kp c w Dv Dc.
 replace ((l-1)*(w-c))%Z with (((l-1)*w+kp)-(kp+(l-1)*c))%Z by ring. apply Z.divide_sub_r;[exact Dv|exact Dc].
Qed.
End lin3xz0_cell.

Module lin3xz3_num.
(* The band AP .. 9 X has no thin set at either the root or an upper row.  Integers only.
   adicAt P f y : the price y of a row of size P is -w modulo 2^V, 3 | 3 w, 19 P <= 3 w <= P^2, and 2^V is large against the floor 4^f (lin3xx3_fit.floorOK), 4^f against P^2.
   sliver_empty : no price between AP and 8 X + 11 P + 95;   below_empty : none with 512 X - 40 4^f < 15 A <= 512 X;
   above_empty  : where the whole train does not fall (lin3xx3_deep.deep_window) there is no price either. *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition adicAt (P f:nat) (y:Z) : Prop := lin3xx3_fit.floorOK P f /\ exists V w,0<=V<=2*Z.of_nat P /\ (2^V | 3*y+3*w) /\ 19*Z.of_nat P<=3*w<=Z.of_nat P*Z.of_nat P /\ 1000*scale f<=2^V /\ Z.of_nat P*Z.of_nat P<=scale f.
Lemma small_zero D n : (D | n) -> -D<n<D -> n=0.
Proof. intros (c & E) B. destruct (Z.lt_trichotomy c 0) as [C|[C|C]];[exfalso;nia|subst c;lia|exfalso;nia]. Qed.
Lemma four_mod5 n : exists q,4^Z.of_nat n=5*q+1 \/ 4^Z.of_nat n=5*q+4.
Proof.
 induction n as [|n (q & [E|E])];[exists 0;left;reflexivity| |];rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;rewrite E.
 - exists (4*q). right. ring. - exists (4*q+3). left. ring.
Qed.
Lemma pow_div V n : 0<=V<=2*Z.of_nat n -> (2^V | 4^Z.of_nat n).
Proof. intro H. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. Qed.
(* Divide the window of lin3xx3_deep.deep_window by 4^t. *)
Lemma window_split P f t D : (t<P)%nat -> 8*scale (P-t)-160*scale (f+t)<scale t*D<8*scale (P-t)+15*scale f+50 ->
 ((2*t<=P)%nat /\ 8*scale (P-2*t)-160*scale f<D<8*scale (P-2*t)+160*scale f) \/ ((P<2*t)%nat /\ D<15*scale f+58).
Proof.
 intros T (Lo & Hi). pose proof (lin3e774_residue.scale_pos t) as T0. pose proof (lin3e774_residue.scale_pos f) as F0.
 rewrite (lin3e774_residue.scale_add f t) in Lo. destruct (le_lt_dec (2*t) P) as [L|L].
 - left. split;[exact L|]. assert (E:scale (P-t)=scale t*scale (P-2*t)) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). rewrite E in Lo,Hi.
   set (y:=scale t) in *. set (F:=scale f) in *. split.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. lia.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
 - right. split;[exact L|]. pose proof (lin3xu9_mark.scale_mono (P-t) t ltac:(lia)) as M. set (y:=scale t) in *. set (F:=scale f) in *.
   apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
Qed.
Section Num.
Variables (P f:nat) (y:Z).
Hypothesis Ad : adicAt P f y.
(* A gap smaller than eight LpN would force 3*y+3*w to equal 32*X.
   Both are multiples of the same power of two, and the difference would
   be smaller than that power. Equality is impossible modulo three. *)
Local Notation X := (4^Z.of_nat P).
Theorem toll_gap t : 3*t=32*X-9*Z.of_nat P-20 -> y<t -> y+8*Z.of_N (lin3b1_jump.LpN f)<=t.
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T L.
 pose proof (lin3e17_law.LpN_Z f) as H. rewrite Nat2Z.inj_succ,Z.pow_succ_r in H by lia.
 unfold lin3e774_residue.scale in Sm,Sq.
 assert (D:(2^V | 3*y+3*w-32*X)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,pow_div;exact Vb]).
 destruct (Z_le_gt_dec (y+8*Z.of_N (lin3b1_jump.LpN f)) t);[assumption|].
 pose proof (small_zero _ _ D ltac:(lia)). lia.
Qed.
Theorem sliver_empty : ~(8*X-3*Z.of_nat P-12<y<8*X+11*Z.of_nat P+95).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B.
 assert (D2:(2^V | 3*y+3*w-24*X)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,pow_div;exact Vb]).
 pose proof (small_zero _ _ D2 ltac:(lia)). lia.
Qed.
Local Notation E := (15*chargeAt P y-512*X).
Local Notation D0 w := (60*w-180*Z.of_nat P-240).
Lemma shift w : E+D0 w=20*(3*y+3*w)-512*X.
Proof. unfold lin3e772_index.chargeAt. ring. Qed.
Lemma not_zero w : 20*(3*y+3*w)-512*X<>0.
Proof. destruct (four_mod5 P) as (q & [Q|Q]);rewrite Q;lia. Qed.
Lemma far V w : 0<=V<=2*Z.of_nat P -> (2^V | 3*y+3*w) -> (2^V | E+D0 w).
Proof. intros Vb Dv. rewrite shift. apply Z.divide_sub_r;apply Z.divide_mul_r;[exact Dv|exact (pow_div _ _ Vb)]. Qed.
Theorem below_empty : ~(512*X-40*scale f<15*chargeAt P y<=512*X).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. pose proof (small_zero _ _ Fr ltac:(lia)). lia.
Qed.
Theorem above_empty t : (t<P)%nat -> 0<E -> ~(8*scale (P-t)-160*scale (f+t)<scale t*E<8*scale (P-t)+15*scale f+50).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T E0 B.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. 
 assert (Dp:0<D0 w) by lia. assert (Dl:D0 w<=20*scale f) by lia.
 destruct (window_split P f t E T B) as [(T2 & Lo & Hi)|(_ & Sl)].
 2:{ pose proof (small_zero _ _ Fr ltac:(lia)). lia. }
 set (Y:=8*scale (P-2*t)) in *.
 assert (Ys:Y=2^(2*Z.of_nat (P-2*t)+3)) by (unfold Y,lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by (clear - Dv E0 F1 Fr Nz Vb W1;lia);rewrite Z.pow_add_r by (clear - Dv E0 F1 Fr Nz Vb W1;lia);change (2^3) with 8;ring).
 destruct (Z_le_gt_dec V (2*Z.of_nat (P-2*t)+3)) as [L|L].
 - assert (Dy:(2^V | E+D0 w-Y)) by (apply Z.divide_sub_r;[exact Fr|rewrite Ys;apply lin3ex5_tie.pow2_div;lia]).
   pose proof (small_zero _ _ Dy ltac:(clear - Dl Dp Dv Dy F1 Fr Hi Lo Nz Sm Sq Vb W1 Y Ys;lia)) as Zz. rewrite shift in Zz.
   destruct (lin3xx1_num.four_mod3 (Z.of_nat P) ltac:(lia)) as (a & Ea). destruct (lin3xx1_num.four_mod3 (Z.of_nat (P-2*t)) ltac:(lia)) as (b & Eb).
   unfold Y,lin3e774_residue.scale in Zz. clear - Dp Dv Dy E0 Ea Eb F1 Fr Nz Vb W1 Y Zz;lia.
 - destruct Fr as (c & Ec). assert (C1:1<=c) by (destruct (Z_le_gt_dec c 0) as [C|C];[exfalso;assert (c*2^V<=0) by (apply Z.mul_nonpos_nonneg;(clear - C Dv Vb;lia));(clear - Dp Dv E0 Ec F1 H Nz Vb W1;lia)|(clear - C Dv;lia)]).
   assert (1*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;(clear - C1 Dv Vb;lia)).
   assert (Two:2*Y<=2^V) by (rewrite Ys;replace (2*2^(2*Z.of_nat (P-2*t)+3)) with (2^(1+(2*Z.of_nat (P-2*t)+3))) by (rewrite Z.pow_add_r by lia;reflexivity);apply Z.pow_le_mono_r;lia).
   clear - Dl Dv Ec F1 H Hi Nz Sm Sq Two Vb Y;lia.
Qed.
End Num.
End lin3xz3_num.

Module lin3xz3_adic.
(* A common floor for a marker at the root or in any row above it.
   i is the index in lamT and kapT, with i = 0 at the root.
   The floor 8(k+j)+80 serves every i <= S j. The applications take
   i = S j for an upper row and i = j = 0 at the root. *)
Import Znumtheory lin3e41_tow.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition floorR (k j:nat) : nat := (8*(k+j)+80)%nat.
Lemma grow46 q : 50*(Z.of_nat q+6)<=4^(Z.of_nat q+6).
Proof. induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+6) with (Z.succ (Z.of_nat q+6)) by lia. rewrite Z.pow_succ_r by lia. lia. Qed.
Lemma div_join D y c W w : (D | y-c) -> (D | 3*c+W) -> W=3*w -> (D | 3*y+3*w).
Proof. intros A B E. replace (3*y+3*w) with (3*(y-c)+(3*c+W)) by (rewrite E;ring). apply Z.divide_add_r;[apply Z.divide_mul_r;exact A|exact B]. Qed.
Section Row.
Variables (k j i:nat).
Hypothesis I : (i<=S j)%nat.
Hypothesis K : (6<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation P := (lin3e38_lvl.PL k (S i)).
Local Notation s := (Z.of_nat k+Z.of_nat j).
Lemma four_k : 50*Z.of_nat k<=4^Z.of_nat k.
Proof. clear - K. pose proof (grow46 (k-6)) as G. replace (Z.of_nat (k-6)+6) with (Z.of_nat k) in G by lia. exact G. Qed.
Lemma size_low : 1000*Z.of_nat k<=Z.of_nat P.
Proof.
 clear - K. pose proof (lin3xy4_adic.size_at k (S i) ltac:(lia)) as E. pose proof four_k as G.
 assert (B:4<=4^Z.of_nat (S i)) by (change 4 with (4^1) at 1;apply Z.pow_le_mono_r;lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (46*4^Z.of_nat k-8) ltac:(lia) B). lia.
Qed.
Lemma floor_pow : scale (floorR k j)=2^96*2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. symmetry. etransitivity;[symmetry;apply Z.pow_add_r;lia|]. apply (f_equal (Z.pow 2)). lia.
Qed.
Lemma pow_floor : 1000*scale (floorR k j)<=2^(16*(s+11)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. set (e:=2*Z.of_nat (8*(k+j)+80)). assert (E:16*(s+11)=16+e) by (unfold e;lia). assert (E0:0<=e) by (unfold e;lia). rewrite E. clearbody e. clear E.
 rewrite Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) E0) as Q. change (2^16) with 65536. generalize dependent (2^e). intros q Q. lia.
Qed.
Lemma floors : lin3xx3_fit.floorOK P (floorR k j) /\ Z.of_nat P*Z.of_nat P<=scale (floorR k j).
Proof.
 pose proof size_low as Lo.
 assert (Tp:Z.of_nat P<=2^(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)).
 { refine (Z.le_trans _ _ _ (lin3xy4_adic.size_top k (S i) ltac:(lia)) _). apply Z.pow_le_mono_r;lia. }
 set (p:=Z.of_nat P) in *.
 assert (P0:1000<=p) by lia.
 assert (Lm:Z.of_nat (lin3e714_train.limit P)=(4*p+16)^2) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 assert (Pp:1000*p<=p*p) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:(4*p+16)^2+2<=17*p^2) by lia.
 assert (S2:((4*p+16)^2+2)^4<=(17*p^2)^4) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:(17*p^2)^4=83521*p^8) by ring.
 assert (U8:p*p<=p^8) by (replace (p^8) with (p*p*p^6) by ring;assert (1<=p^6) by (change 1 with (1^6);apply Z.pow_le_mono_l;lia);rewrite <-(Z.mul_1_r (p*p)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P8:p^8<=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))).
 { clear - Tp P0. set (e:=2*(Z.of_nat k+Z.of_nat (S (S j)))+4) in *. assert (E0:0<=e) by (unfold e;lia). clearbody e. rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate)). apply Z.pow_le_mono_l. split;[clear - P0;lia|exact Tp]. }
 pose proof floor_pow as Tw.
 set (e3:=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))) in *. rewrite E8 in S2. set (e2:=p^8) in *. set (e1:=((4*p+16)^2+2)^4) in *. change (2^96) with 79228162514264337593543950336 in Tw.
 assert (T1:lin3xw8b_num.thinF P<=scale (floorR k j)).
 { unfold lin3xw8b_num.thinF. rewrite Lm,Tw. fold e1. clearbody e1 e2 e3 p. clear - S2 P8 U8 P0 Pp. lia. }
 assert (T2:p*p<=scale (floorR k j)).
 { rewrite Tw. clearbody e1 e2 e3. clear - U8 P8 P0 Pp. lia. }
 split;[|exact T2]. clear - Lo T1 K J. unfold p in Lo. unfold lin3xx3_fit.floorOK. rewrite lin3e93_sweep.p4_eq.
 split;[clear T1;lia|]. split;[clear -K;unfold floorR;lia|]. split;[clear T1;apply Nat.div_le_lower_bound;unfold floorR;lia|exact T1].
Qed.
(* The same exponent works for the price at the last marker and for
   both earlier prices that determine the fee. *)
Lemma age_room : 16*(s+11)<=lin3e83_law.pK k /\ 16*(s+11)<=2*Z.of_nat (lin3e35_kap.PK k).
Proof.
 clear - K J. pose proof four_k as G4.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0) with 1 in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 clear - G4 Pu K J. unfold lin3e35_kap.PK,lin3e83_law.pK in *. lia.
Qed.
Variables (d:ldat) (r:Z) (u h:nat).
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT i.
Hypothesis Ek : dkap d=lin3e39_inst.kapT k i.
Hypothesis Ep : dP d=P.
Lemma marked : (h<=u)%nat -> Z.of_nat (k+j+11)<=2^Z.of_nat i*Z.of_nat (u-h) ->
 (2^(16*(s+11)) | lin3e573_order.valueAt d r u h-lin3e39_inst.cT k i).
Proof.
 intros Hu Far. exact (lin3xz0_cell.row_adic k i d r u h (s+11) (16*(s+11)) K Ld El Ek Hu
   ltac:(clear;lia) (proj1 age_room) ltac:(clear - Far;rewrite <-Z.mul_assoc;lia)).
Qed.
Theorem value_adicAt : (h<=u)%nat -> Z.of_nat (k+j+11)<=2^Z.of_nat i*Z.of_nat (u-h) ->
 lin3xz3_num.adicAt (dP d) (floorR k j) (lin3e573_order.valueAt d r u h).
Proof.
 intros Hu Far. destruct floors as (Fo & Sq). rewrite Ep. split;[exact Fo|]. pose proof (lin3xy4_adic.wd_cone k K i) as Co. cbv zeta in Co. destruct Co as ((w & W0 & Ew) & W1 & W2 & P0).
 pose proof size_low as Lo. set (a:=s+11).
 pose proof (lin3xy4_adic.wd_fix k (16*a) K ltac:(unfold a;lia) (proj2 age_room) i) as Fx.
 pose proof (marked Hu Far) as Av.
 exists (16*a),w. split;[unfold a;lia|]. split.
 { apply (div_join _ _ _ _ _ Av Fx Ew). }
 split;[rewrite <-Ew;split;[exact W1|exact W2]|]. split;[|exact Sq]. unfold a. exact pow_floor.
Qed.
End Row.
End lin3xz3_adic.

Module lin3zg_restnum.
(* The fee's rest in closed form, for any prices b, c, x: with X = 4^P, A = 12P+16+4x, 24 X < A and 15 A <= 472 X it is rf P b c x > 0. *)
Import lin3e35_kap lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
Local Notation scale := lin3e774_residue.scale.
Definition rf (P:nat) (b c x:Z) : Z := let X:=4^Z.of_nat P in 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_num P b c x : lin3e42_fast.RegA P -> 0<=b -> 0<=c -> 0<=x -> 24*4^Z.of_nat P<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*4^Z.of_nat P ->
 Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)=rf P b c x /\ 0<rf P b c x.
Proof.
 intros RA B0 C0 X0 Lo Hi. pose proof (proj1 RA) as Rg. pose proof (proj1 (proj2 RA)) as Ch. set (X:=4^Z.of_nat P) in *.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.UK_R P Rg) as UE. pose proof (lin3e38_sz.Cw_R P Rg) as CwE.
 pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e39_sz.OGPE_R P Rg) as OP.
 pose proof (lin3xu3_num.need_form P Rg Ch) as Nd. pose proof (lin3e722_cap.og_full P RA) as OG. cbv zeta in OG.
 pose proof (proj1 Rg) as Big.
 assert (Xp:0<X) by (apply Z.pow_pos_nonneg;(clear - Big;lia)).
 assert (Sc:scale P=X) by reflexivity.
 assert (S1:scale (S P)=4*X) by (unfold scale,X;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 assert (E2:16*4^Z.of_nat (P+P-2)=X*X) by (unfold X;replace (Z.of_nat (P+P-2)) with (Z.of_nat P+Z.of_nat P-2) by (clear - Big;lia);rewrite <-Z.pow_add_r by (clear - Big;lia);
   replace (Z.of_nat P+Z.of_nat P) with (2+(Z.of_nat P+Z.of_nat P-2)) at 2 by ring;rewrite Z.pow_add_r by (clear - Big;lia);reflexivity).
 assert (E3:4*4^Z.of_nat (2*S P-3)=X*X) by (unfold X;replace (Z.of_nat (2*S P-3)) with (Z.of_nat P+Z.of_nat P-1) by (clear - Big E2 Nd Sc X;lia);rewrite <-Z.pow_add_r by (clear - Big;lia);
   replace (Z.of_nat P+Z.of_nat P) with (1+(Z.of_nat P+Z.of_nat P-1)) at 2 by ring;rewrite Z.pow_add_r by (clear - Big E2 Nd Sc X;lia);reflexivity).
 destruct (lin3xu9_price.cost_sum P P (lin3e775_seed.lowStart P x) ltac:(lia)) as (_ & _ & _ & Cs).
 replace (P+P+2)%nat with (2*P+2)%nat in Cs by (clear;lia).
 assert (X5:1000<=X) by (pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat P) ltac:(lia) ltac:(lia));unfold X;lia).
 assert (XX:1000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 split.
 { unfold lin3e271_full.train_cost,gz. fold X.
   assert (G0:0<=(128*X+1)*b+OGc (S P) (KR P) true) by (assert (0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;(clear - B0 Cs E2 E3 Nd Sc X X5;lia));assert (0<=X*X) by (apply Z.mul_nonneg_nonneg;(clear - X Xp;lia));(clear - Cs E2 E3 H Nd OG Sc X X5;lia)). rewrite (Z2N.id _ G0).
   unfold lin3e775_walk.shortCost,lin3e775_walk.shortE in *. unfold lin3e775_bill.evenValue,lin3e775_bill.afterValue in *.
   unfold PEc in OP. rewrite CwE,KE in OP. replace (S P-1)%nat with P in OP by (clear - Big;lia).
   unfold lin3e227_upper.tollL. rewrite UE,KE. cbn [hdd Z.of_nat] in *. rewrite KE in G0,OG.
   assert (XL:3*(X*Z.of_N (LpN P))=4*(X*X)-X) by (replace (3*(X*Z.of_N (LpN P))) with (X*(3*Z.of_N (LpN P))) by ring;rewrite LA;unfold X;ring).
   assert (L2:3*Z.of_N (LpN (2*P+2))=64*(X*X)-1).
   { pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
     rewrite !Z.pow_add_r in E by (clear - Big Sc X X5;lia). change (4^3) with 64 in E. fold X in E. clear - E X;lia. }
   assert (B0':0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;(clear - B0;lia)).
   rewrite Z2N.id by (clear - C0 LA OG XX B0';lia). rewrite S1 in *. rewrite Sc in Nd. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale in *. fold X in OP,Cs,Nd,LA|-*.
   unfold rf. cbv zeta. fold X. clear - OP Cs E2 E3 XL L2 Nd LA. lia. }
 assert (Xb:0<=X*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Xx:X*(60*x)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Big Cs E3 Hi LA Nd Sc X Xp;lia)).
 unfold rf. cbv zeta. fold X. clear - XX Xb Xx B0 C0 X0. lia.
Qed.
End lin3zg_restnum.

Module lin3xy4_rest.
(* The thin set misses the rest of the fee at any row, by its 2-adic residue (thinL_none, thin7_none), and the rest in closed form (restForm, rest_form).
   Pure integers, no machine. *)
Import Znumtheory lin3e35_kap lin3b1_jump lin3xx1_num.
Local Open Scope Z_scope.
Section Thin.
Variables (P n n1:nat) (Kc h g1 B0:Z).
Local Notation Nc := (Kc-18*Z.of_nat P-20).
Hypotheses (Hq:(n<=2*P+2)%nat) (Kc0:0<Kc) (Hu:exists m,13<=m /\ Nc=3*m+1) (H0:0<=h) (HV:h<=Z.of_nat (S n))
 (Hd:(2^(2*h) | 3*g1+Kc)) (Hg:0<g1)
 (Hn:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (lin3xw8b_num.thinF P).
Local Notation R := (3*g1+Kc).
Local Notation Q := (4^Z.of_nat (S n)).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S n)) with (h+(Z.of_nat (S n)-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*B0=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 n). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). clear - H Hd Hg Kc0;lia. Qed.
Lemma win_b : ~(-F<B0-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=n)%nat ->
 ((w<=n1)%nat /\ -13<lin3xw8b_num.eL B0 (Z.to_N g1) w<lin3xw8b_num.lowW w) \/ lin3xw8b_num.midW w (lin3xw8b_num.eL B0 (Z.to_N g1) w) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (lin3xw8b_num.low_F P w (Nat.le_trans _ _ _ W Hq)) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(clear - Hd;lia)) as (y & Ey). fold Y in Ey.
 assert (Ew:3*lin3xw8b_num.eL B0 (Z.to_N g1) w=R+8*Y-8*Q-Nc-8) by (unfold lin3xw8b_num.eL;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*lin3xw8b_num.eL B0 (Z.to_N g1) w-8*Y+Nc+8)).
 { replace (3*lin3xw8b_num.eL B0 (Z.to_N g1) w-8*Y+Nc+8) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=lin3xw8b_num.eL B0 (Z.to_N g1) w) in *. unfold lin3xw8b_num.lowW,lin3xw8b_num.midW in *. fold e in Ws.
 destruct (tri h (Z.of_nat (S w)) H0 ltac:(lia)) as [T|[T|T]];fold Y in T.
 - assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+8*Y) by ring;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,T]).
   destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy2:(D | 3*(e-Y+1)+Nc+5)) by (replace (3*(e-Y+1)+Nc+5) with ((3*e+Nc+8)-3*Y) by ring;apply Z.divide_sub_r;[exact Dy|apply Z.divide_mul_r,T]).
     pose proof (div_small D _ ltac:(clear - Dy Dy2 Dz Em F0 Hd Hs Kc0 T Y e;lia) Dy2 ltac:(clear - A B Dy Dy2 Dz Em F0 Hd Hq Hs Kc0 Lp Lw M T W Y e;lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     pose proof (div_small D _ ltac:(clear - Dy Dz Em F0 Hd Hs Kc0 Lp T Y e;lia) Dy ltac:(clear - A B Dy Dz Em Ew F0 Hd Hn Hq Hs Kc0 Lp Lw M N3 T Y e;lia)). lia.
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by (clear - Dz Hd Hn N3 T Y e;lia);apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     assert (Dy2:(D | 3*(e-Y+1)+Nc+5+3*Y)) by (replace (3*(e-Y+1)+Nc+5+3*Y) with (3*e+Nc+8) by ring;exact Dy).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
   + pose proof (div_small D _ ltac:(clear - Dz Em Ew F0 Hd Hs Kc0 Lp Y e;lia) Dz ltac:(clear - A B Dz Em Ey F0 Hd Hq Hs Kc0 Lp Lw M T W Y e;lia)). lia.
Qed.
Theorem thinL_none : ~lin3xw8b_num.thinL P n n1 B0 (Z.to_N g1).
Proof.
 unfold lin3xw8b_num.thinL. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
Theorem thin7_none P Kc h g1 : 0<Kc -> (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) -> 0<=h -> 2*h<=2*Z.of_nat P+5 -> (2^(2*h) | 3*g1+Kc) -> 0<g1 ->
 lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h) -> ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. intros K0 Hu H0 HV Hd Hg Hn Hs. exact (thinL_none P (2*P+2) (2*P+1) Kc h g1 (lin3xw8_pick.needR P) (le_n _) K0 Hu H0 ltac:(clear - HV Hd;lia) Hd Hg Hn Hs). Qed.
Lemma seek_neg p T v : T<0 -> lin3e775_clock.seek (S p) T v=(S p,T,v).
Proof. intro H. cbn [lin3e775_clock.seek]. destruct (Z.ltb_spec T 0);[reflexivity|lia]. Qed.
Lemma seek_any n T v : (1<=n)%nat -> T<0 -> lin3e775_clock.seek n T v=(n,T,v).
Proof. intros N H. destruct n as [|p];[lia|exact (seek_neg p T v H)]. Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variables (P:nat) (x b c:Z).
Hypotheses (RA:lin3e42_fast.RegA P) (M4:(P mod 4=0)%nat) (B0:0<=b) (C0:0<=c) (X0:0<=x).
Local Notation X := (4^Z.of_nat P).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_form : 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 (exists v,lin3xu2_core.cascade P 0 x=(nil,(P,P,lin3e775_seed.lowStart P x,v))) /\
 restForm=Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x) /\ 0<restForm.
Proof.
 intros Lo Hi. pose proof (proj1 RA) as Rg.
 assert (Ls:lin3e775_seed.lowStart P x<0) by (clear - Lo;unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
 pose proof (proj1 Rg) as Big. destruct (lin3zg_restnum.rest_num P b c x RA B0 C0 X0 Lo Hi) as (Fm & Pos).
 split;[|exact (conj (eq_sym Fm) Pos)].
 unfold lin3xu2_core.cascade,lin3e775_law.priceSeek. rewrite (seek_any P _ _ ltac:(lia) Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. eexists. reflexivity.
Qed.
End Rest.
End lin3xy4_rest.

Module lin3xz6_num.
(* The K1 ladder at the collision cell.
     A row entered on the front F1 reads its word behind K1, which needs needG P = 8 L_(2P+1) - 6P - 4 (behind KE: needR P = 8 L_(2P+2) - 6P - 4); the rungs are w <= 2P + 1.
     need_G     : needG from needR;   pickG : thinG, or the rest holds the word with thinF P to spare, or some rung of the K1 ladder takes it;
     thinG_none : thinG holds no rest g1 with 2^(2h) | 3 g1 + Kc, Kc = 18 P + 21 modulo 3 (lin3xy4_rest.thin7_none, the same argument).  Row-free: P alone. *)
Import lin3b1_jump lin3e93_sweep lin3e20_zone lin3xw8_pick lin3xw8b_num Znumtheory.
Local Open Scope Z_scope.
Local Opaque p4.
Definition needG P : Z := Z.of_N (lin3e126_foldz.bneedG (2*P+2)).
Lemma need_G P : needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4.
Proof.
 intros N. unfold needG. unfold needR in N.
 pose proof (lin3xw2_room.need_shift (2*P+2) ltac:(lia)) as S0.
 replace (2*P+2-1)%nat with (2*P+1)%nat in S0 by lia. lia.
Qed.
Definition thinG P := thinL P (2*P+1) (2*P) (needG P).
Theorem pickG P g1 : needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needG P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thinG P g1 \/ readyB true P g1.
Proof.
 intros Nd Res Up. unfold readyB,lin3xw2_room.holdsB,lin3xw2_room.topB. cbv zeta.
 replace (2*P+2-1)%nat with (2*P+1)%nat by lia.
 exact (pickL P (2*P+1) (2*P) (needG P) g1 ltac:(lia) ltac:(lia)
   Nd (lin3e126_foldz.bneedG (2*P+2)) eq_refl Res Up).
Qed.
Theorem thinG_none P Kc h g1 : 0<Kc -> (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) -> 0<=h -> 2*h<=2*Z.of_nat P+5 -> (2^(2*h) | 3*g1+Kc) -> 0<g1 ->
 needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 -> 12*thinF P+4*Kc+5000<2^(2*h) -> ~thinG P (Z.to_N g1).
Proof. intros K0 Hu H0 HV Hd Hg Hn Hs. exact (lin3xy4_rest.thinL_none P (2*P+1) (2*P) Kc h g1 (needG P) ltac:(clear - Hd;lia) K0 Hu H0 ltac:(clear - HV Hd;lia) Hd Hg Hn Hs). Qed.
End lin3xz6_num.
