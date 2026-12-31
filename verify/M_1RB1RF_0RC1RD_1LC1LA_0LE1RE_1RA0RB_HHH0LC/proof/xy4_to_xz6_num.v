(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require e111_conv_to_int lin3e9_inv lin3b1_jump lin3e35_kap lin3e93_sweep.
From L3 Require Import e15_to_e17_bval e225_to_e226_exit e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow
 e445_to_i49_final e478_to_e478_gen e702_to_xd9_head e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res exi_to_xx3_fit e556_to_i44_tape
 e573_to_e601_four f57_to_xw7_clock f80_to_xv9_deep w58_to_xw2_room.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.


Module lin3xz3_num.
(* The band AP .. 9 X has no thin set at either the root or an upper row.  Integers only.
   adicAt P f y : the price y of a row of size P is -w modulo 2^V, 3 | 3 w, 19 P <= 3 w <= P^2, and 2^V is large against the floor 4^f (lin3xx3_fit.floorOK), 4^f against P^2.
   below_empty : none with 512 X - 40 4^f < 15 A <= 512 X;
   above_empty  : the amount left for a whole train cannot be smaller than the floor. *)
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition adicAt (P f:nat) (y:Z) : Prop := lin3xx3_fit.floorOK P f /\ exists V w,0<=V<=2*Z.of_nat P /\ (2^V | 3*y+3*w) /\ 19*Z.of_nat P<=3*w<=Z.of_nat P*Z.of_nat P /\ 1000*scale f<=2^V /\ Z.of_nat P*Z.of_nat P<=scale f.
Lemma small_zero D n : (D | n) -> -D<n<D -> n=0.
Proof. intros (c & E) B. destruct (Z.lt_trichotomy c 0) as [C|[C|C]];[exfalso;nia|subst c;lia|exfalso;nia]. Qed.
Lemma four_mod3 n : exists q,4^Z.of_nat n=3*q+1.
Proof. destruct n as [|n];[exists 0;reflexivity|eexists;apply lin3e35_hcr.pow4_L]. Qed.
Lemma power_split V e : 0<=V -> 0<=e -> (2^V | 2^e) \/ 2*2^e<=2^V.
Proof.
 intros H E. destruct (Z_le_gt_dec V e).
 - left. apply lin3ex5_tie.pow2_div;lia.
 - right. rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
(* The fee and the near miss above 512 use two kinds of center X.
   With D = 2^V, either D divides 4X or X is at most 3D/4. A nonzero multiple of D
   within D/4 of the center must therefore hit it exactly. *)
Lemma power_hit V n R a :
 0<=V -> a=5 \/ a=8 -> (2^V | R) -> R<>0 ->
 -2^V<4*(R-a*scale n)<2^V -> R=a*scale n.
Proof.
 intros H A Dr Nz B.
 assert (Sp:(2^V | 4*(a*scale n)) \/ 4*(a*scale n)<=3*2^V).
 { unfold lin3e774_residue.scale. rewrite lin3e134_tok.pow4_2 by lia.
   destruct A as [-> | ->].
   - destruct (power_split V (2*Z.of_nat n+2) H ltac:(lia)) as [D|D];
       rewrite Z.pow_add_r in D by lia;change (2^2) with 4 in D.
     + left. replace (4*(5*2^(2*Z.of_nat n))) with (5*(2^(2*Z.of_nat n)*4)) by ring.
       apply Z.divide_mul_r,D.
     + right;lia.
   - destruct (power_split V (2*Z.of_nat n+3) H ltac:(lia)) as [D|D];
       rewrite Z.pow_add_r in D by lia;change (2^3) with 8 in D.
     + left. rewrite (Z.mul_comm 8). apply Z.divide_mul_r,D.
     + right;lia. }
 destruct Sp as [D|D].
 - rewrite Z.mul_sub_distr_l in B.
   pose proof (small_zero _ _ (Z.divide_sub_r _ _ _ (Z.divide_mul_r _ 4 _ Dr) D) B). lia.
 - exfalso. apply Nz. apply (small_zero _ _ Dr). destruct A;pose proof (lin3e774_residue.scale_pos n);nia.
Qed.
Lemma pow_div V n : 0<=V<=2*Z.of_nat n -> (2^V | 4^Z.of_nat n).
Proof. intro H. rewrite lin3e134_tok.pow4_2 by lia. apply lin3ex5_tie.pow2_div. lia. Qed.
(* Express the window in units of 4^t. If the subtraction P−2t
   truncates, the center is 8 and positivity gives the lower bound. *)
Lemma window_split P f t R : 0<R ->
 8*scale (P-t)-160*scale (f+t)<scale t*R<8*scale (P-t)+15*scale f+50 ->
 8*scale (P-2*t)-160*scale f<R<8*scale (P-2*t)+160*scale f.
Proof.
 intros R0 [L H]. pose proof (lin3e774_residue.scale_pos t).
 pose proof (lin3e774_residue.scale_pos f).
 rewrite lin3e774_residue.scale_add in L. split.
 - destruct (le_lt_dec (2*t) P) as [T|T].
   + replace (P-t)%nat with (t+(P-2*t))%nat in L by lia.
     rewrite lin3e774_residue.scale_add in L. apply (Z.mul_lt_mono_pos_l (scale t));nia.
   + replace (P-2*t)%nat with 0%nat by lia. change (scale 0) with 1;lia.
 - pose proof (lin3xu9_mark.scale_mono (P-t) (t+(P-2*t)) ltac:(lia)) as U.
   rewrite lin3e774_residue.scale_add in U. apply (Z.mul_lt_mono_pos_l (scale t));nia.
Qed.
Section Num.
Variables (P f:nat) (y:Z).
Hypothesis Ad : adicAt P f y.
(* The price keeps a distance of eight LpN from the toll, on either side.
   A smaller one would force 3*y+3*w to equal 32*X.
   Both are multiples of the same power of two, and the difference would
   be smaller than that power. Equality is impossible modulo three. *)
Local Notation X := (4^Z.of_nat P).
Theorem toll_gap t : 3*t=32*X-9*Z.of_nat P-20 -> y+8*Z.of_N (lin3b1_jump.LpN f)<=t \/ t+8*Z.of_N (lin3b1_jump.LpN f)<=y.
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T.
 pose proof (lin3e17_law.LpN_Z f) as H. rewrite Nat2Z.inj_succ,Z.pow_succ_r in H by lia.
 unfold lin3e774_residue.scale in Sm,Sq.
 assert (D:(2^V | 3*y+3*w-32*X)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,pow_div;exact Vb]).
 destruct (Z_le_gt_dec (y+8*Z.of_N (lin3b1_jump.LpN f)) t);[left;assumption|].
 destruct (Z_le_gt_dec (t+8*Z.of_N (lin3b1_jump.LpN f)) y);[right;assumption|exfalso].
 pose proof (small_zero _ _ D ltac:(lia)). lia.
Qed.
Local Notation E := (15*chargeAt P y-512*X).
Local Notation D0 w := (60*w-180*Z.of_nat P-240).
Lemma shift w : E+D0 w=20*(3*y+3*w)-512*X.
Proof. unfold lin3e772_index.chargeAt. ring. Qed.
Lemma shifted w : exists q,E+D0 w=3*q+1.
Proof.
 destruct (four_mod3 P) as (m & M).
 exists (20*(y+w)-512*m-171). rewrite shift;lia.
Qed.
Lemma far V w : 0<=V<=2*Z.of_nat P -> (2^V | 3*y+3*w) -> (2^V | E+D0 w).
Proof. intros Vb Dv. rewrite shift. apply Z.divide_sub_r;apply Z.divide_mul_r;[exact Dv|exact (pow_div _ _ Vb)]. Qed.
Theorem below_empty : ~(512*X-40*scale f<15*chargeAt P y<=512*X).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B.
 destruct (shifted w) as (q & Q).
 pose proof (small_zero _ _ (far V w Vb Dv) ltac:(lia)). lia.
Qed.
Theorem above_empty t : (t<P)%nat -> 0<E -> ~(8*scale (P-t)-160*scale (f+t)<scale t*E<8*scale (P-t)+15*scale f+50).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T E0 B.
 destruct (shifted w) as (q & Q).
 pose proof (window_split P f t E E0 B) as I.
 pose proof (power_hit V (P-2*t) (E+D0 w) 8 (proj1 Vb) (or_intror eq_refl)
   (far V w Vb Dv) ltac:(lia) ltac:(lia)) as H.
 destruct (four_mod3 (P-2*t)) as (m & M). unfold lin3e774_residue.scale in H. lia.
Qed.
End Num.
End lin3xz3_num.

Module lin3xz3_adic.
(* A floor for the marker of any entry i of the table. The root is the
   entry 0. *)
Import lin3e41_tow.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition floorR (k i:nat) : nat := (8*(k+i)+72)%nat.
Section Row.
Variables (k i:nat).
Hypothesis I : (i+4<=k)%nat.
Local Notation P := (lin3e38_lvl.PL k (S i)).
Local Notation s := (Z.of_nat k+Z.of_nat i).
Lemma size_low : 1000*Z.of_nat k<=Z.of_nat P.
Proof.
 pose proof (lin3i43_lean.size_at k (S i) ltac:(lia)) as E. pose proof (lin3f62_scale.line_pow k ltac:(lia)) as G.
 assert (B:4<=4^Z.of_nat (S i)) by (change 4 with (4^1) at 1;apply Z.pow_le_mono_r;lia).
 pose proof (Z.mul_le_mono_nonneg_r _ _ (46*4^Z.of_nat k-8) ltac:(lia) B). lia.
Qed.
Lemma pow_floor : 1000*scale (floorR k i)<=2^(16*(s+10)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3e134_tok.pow4_2 by lia.
 replace (16*(s+10)) with (16+2*Z.of_nat (8*(k+i)+72)) by lia.
 rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|lia].
Qed.
Lemma floors : lin3xx3_fit.floorOK P (floorR k i) /\ Z.of_nat P*Z.of_nat P<=scale (floorR k i) /\
 64*lin3xw8b_num.thinF P<=scale (floorR k i).
Proof.
 pose proof size_low as Lo. pose proof (lin3i43_lean.size_top k (S i) ltac:(lia)) as T.
 set (e:=2*(Z.of_nat k+Z.of_nat (S i))+4) in T.
 assert (B:Z.of_nat (lin3e714_train.limit P)+2<=2^(e*2+6)).
 { assert (E:0<=e) by (unfold e;lia). clearbody e.
   replace (e*2+6) with (6+(e+e)) by ring. rewrite !Z.pow_add_r by lia. change (2^6) with 64.
   unfold lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. nia. }
 assert (F:64*lin3xw8b_num.thinF P<=scale (floorR k i)).
 { apply Z.le_trans with (2^14*2^(e*2+6)).
   - unfold lin3xw8b_num.thinF,e111_conv_to_int.lin3e111_marg.BQ,lin3e93_sweep.passesZ. lia.
   - rewrite <- Z.pow_add_r by (unfold e;lia).
     unfold lin3e774_residue.scale,floorR. rewrite lin3e134_tok.pow4_2 by lia.
     apply Z.pow_le_mono_r;unfold e;lia. }
 pose proof (lin3xw8b_num.low_F P P ltac:(lia)) as L. split;[|split;[|exact F]].
 - unfold lin3xx3_fit.floorOK. rewrite lin3e93_sweep.p4_eq. unfold floorR in *.
   split;[lia|]. split;[lia|]. split;[apply Nat.div_le_lower_bound;lia|refine (Z.le_trans _ _ _ _ F);lia].
 - unfold lin3xw8b_num.lowW in L. lia.
Qed.
(* The same exponent works for the price at the last marker and for
   both earlier prices that determine the fee. *)
Lemma age_room : (2*(8*(k+i+10))<=lin3e35_kap.PbK k)%nat.
Proof.
  pose proof (lin3f62_scale.line_pow k ltac:(lia)).
  pose proof (lin3e35_hcr.lK_Z k ltac:(lia)).
  unfold lin3e35_kap.PbK, lin3e35_kap.P0K. lia.
Qed.
Variables (r:Z) (u h:nat).
Local Notation d := (mkLd k i).
Hypothesis Ld : LvD d.
Lemma marked : (h<=u)%nat -> Z.of_nat (k+i+10)<=2^Z.of_nat i*Z.of_nat (u-h) ->
 (2^(16*(s+10)) | lin3e573_order.valueAt d r u h-lin3e39_inst.cT k i).
Proof.
  intros Hu Far. set (a := (8*(k+i+10))%nat).
  assert (G : (a<=8*2^i*(u-h))%nat).
  { unfold a. apply Nat2Z.inj_le. rewrite !Nat2Z.inj_mul, Nat2Z.inj_pow.
    change (Z.of_nat 2) with 2. change (Z.of_nat 8) with 8. lia. }
  replace (2^(16*(s+10))) with (4^Z.of_nat a)
    by (rewrite lin3e134_tok.pow4_2 by lia; f_equal; unfold a; lia).
  apply (lin3xw7_clock.price_digits d r k i u h a ltac:(lia) Ld eq_refl eq_refl Hu age_room G).
Qed.
Theorem value_adicAt : (h<=u)%nat -> Z.of_nat (k+i+10)<=2^Z.of_nat i*Z.of_nat (u-h) ->
 lin3xz3_num.adicAt (dP d) (floorR k i) (lin3e573_order.valueAt d r u h).
Proof.
  intros Hu Far. destruct floors as (Fo & Sq & _). change (dP d) with P. split; [exact Fo|].
  pose proof (lin3i43_lean.price_cone k i ltac:(lia)) as [(L & U) _]. pose proof size_low.
  exists (16*(s+10)), (-(lin3e39_inst.cT k i)). split; [lia|]. split.
  - replace (3*lin3e573_order.valueAt d r u h + 3*(-lin3e39_inst.cT k i))
      with (3*(lin3e573_order.valueAt d r u h - lin3e39_inst.cT k i)) by ring.
    apply Z.divide_mul_r. exact (marked Hu Far).
  - split; [lia|]. split; [exact pow_floor|exact Sq].
Qed.
End Row.
(* From the date of a row on, its last marker keeps a distance from the
   toll that no register can bridge: at least half of the turns came after
   the marker, so its price has enough settled digits. *)
Theorem clear_after k i r u v : let d:=mkLd k i in
 (i+4<=k)%nat -> lin3e725_tag.plainRow d r -> lin3xw7_clock.dateOK k i u -> (u<=v)%nat -> lin3f56_lean.clearOK d r v.
Proof.
 intros d I A D V w y p x U Y. pose proof (proj1 A) as Vi.
 pose proof (proj1 (lin3e664_prefix.usable d r w Vi)) as B.
 pose proof (Nat.div_mod_eq w 2). pose proof (Nat.mod_upper_bound w 2 ltac:(lia)).
 pose proof (lin3xw7_clock.elapsed k i u (w/2) I D ltac:(lia)) as G.
 pose proof (Nat.mul_le_mono_l (w/2) (w-lin3e659_bound.wideMarker d r w) (2^i) ltac:(lia)) as Far.
 assert (Ad:lin3xz3_num.adicAt p (floorR k i) x).
 { apply (value_adicAt k i I r w _ (proj1 Vi));[lia|].
   pose proof (Nat.le_trans _ _ _ G Far) as Age. apply Nat2Z.inj_le in Age. rewrite Nat2Z.inj_mul,Nat2Z.inj_pow in Age. change (Z.of_nat 2) with 2 in Age. lia. }
 pose proof (lin3xw8b_num.cost_F p y Y) as Cost. pose proof (proj2 (proj2 (floors k i I))) as Fl. change (lin3e38_lvl.PL k (S i)) with p in Fl.
 pose proof (lin3xz3_num.toll_gap p _ x Ad _ (lin3h78_wide.toll_form p (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as Gap.
 pose proof (lin3e17_law.LpN_Z (floorR k i)) as H1. rewrite Nat2Z.inj_succ,Z.pow_succ_r in H1 by lia.
 unfold lin3e774_residue.scale in Fl. lia.
Qed.
End lin3xz3_adic.

Module lin3xy4_rest.
(* The thin set misses the rest of the fee at any row, by its 2-adic residue (thinL_none), and the rest in closed form (restForm, rest_form).
   Pure integers, no machine. *)
Import lin3b1_jump lin3xz3_num.
Local Open Scope Z_scope.
Section Thin.
Variables (P n:nat) (Kc h g1 B0:Z).
Local Notation Nc := (Kc-18*Z.of_nat P-20).
Hypotheses (Hq:(n<=2*P+2)%nat) (Kc0:0<Kc) (Hu:exists m,13<=m /\ Nc=3*m+1) (H0:0<=h) (HV:h<=Z.of_nat (S n))
 (Hd:(2^(2*h) | 3*g1+Kc)) (Hg:0<g1)
 (Hn:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation R := (3*g1+Kc).
Local Notation Q := (4^Z.of_nat (S n)).
(* Set r to three times the deficit, shifted to a multiple
   of D. The low and middle intervals at rung w force r just below
   8·4^(w+1) and 5·4^(w+1), respectively. *)
Theorem thinL_none : ~lin3xw8b_num.thinL P n B0 (Z.to_N g1).
Proof.
 destruct Hu as (m & M & Em). pose proof (lin3e35_hcr.pow4_L n) as Lp.
 set (r:=8*Q-R).
 assert (Dr:(D | r)).
 { apply Z.divide_sub_r;[apply Z.divide_mul_r,pow_div;lia|exact Hd]. }
 assert (Nr:r<>0) by (unfold r;lia).
 unfold lin3xw8b_num.thinL. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - pose proof (small_zero D R Hd ltac:(lia)). lia.
 - apply Nr. exact (small_zero D r Dr ltac:(lia)).
 - pose proof (lin3e35_hcr.pow4_L w) as Lw.
   pose proof (proj2 (lin3xw8b_num.low_F P w (Nat.le_trans _ _ _ W Hq))) as Fw.
   unfold lin3xw8b_num.eL,lin3xw8b_num.midW in Ws. rewrite Z2N.id in Ws by lia.
   unfold lin3xw8b_num.lowW in Ws,Fw.
   assert (Close:exists a,(a=5 \/ a=8) /\ -D<4*(r-a*lin3e774_residue.scale (S w))<0).
   { unfold lin3e774_residue.scale. destruct Ws as [(_ & Low)|Mid].
     - exists 8. split;[right;reflexivity|lia].
     - exists 5. split;[left;reflexivity|lia]. }
   destruct Close as (a & A & L).
   pose proof (power_hit (2*h) (S w) r a ltac:(lia) A Dr Nr ltac:(lia)). lia.
Qed.
End Thin.
Import lin3xw2_room.
(* The shorter top rung and its smaller cost cancel in this formula. *)
Lemma need_at P side : lin3e42_fast.RegA P ->
 Z.of_N (needB side (2*P+2))=(8*Z.of_N (lin3b1_jump.LpN (topB side (2*P+2)))-6*Z.of_nat P-4)%Z.
Proof.
 intros (Rg & Ch & _).
 pose proof (lin3xd0_room.bnE_form P Ch ltac:(pose proof (proj1 Rg);lia)).
 pose proof (need_shift (2*P+2) ltac:(lia)). unfold needB,topB. destruct side;lia.
Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variables (P:nat) (x b c:Z).
Hypotheses (RA:lin3e42_fast.RegA P) (B0:0<=b) (C0:0<=c).
Local Notation X := (4^Z.of_nat P).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_form : 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 (exists v,lin3xu2_core.cascade P 0 x=(nil,(P,P,lin3e775_seed.lowStart P x,v))) /\
 restForm=Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x) /\ 0<restForm.
Proof.
 intros Lo Hi. split.
 { unfold lin3xu2_core.cascade,lin3e775_law.priceSeek.
   destruct P as [|p];[eexists;reflexivity|]. cbn [lin3e775_clock.seek].
   rewrite (proj2 (Z.ltb_lt _ 0)) by (unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
   cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. eexists. reflexivity. }
 pose proof (proj1 RA) as Rg.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.UK_R P Rg) as UE.
 pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Big.
 pose proof (lin3e38_lvk.OG_exact P Rg) as OG. cbv zeta in OG.
 rewrite (lin3v08_short.short_cost_form P P P _ (proj1 (proj2 RA)) ltac:(lia)).
 pose proof (lin3xh4_merge.even_form P (lin3e775_seed.lowStart P x)) as Cs.
 unfold lin3e271_full.train_cost,lin3e271_full.middleFee,lin3e9_inv.gz,restForm. cbv zeta.
 unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale in Cs|-*.
 set (a:=X) in *.
 split.
 - rewrite (Z2N.id ((128*a+1)*b+_)) by lia. rewrite Z2N.id by lia. lia.
 - assert (XX:1000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Xb:0<=a*b) by (apply Z.mul_nonneg_nonneg;lia).
   assert (Xx:a*(60*x)<=a*(472*a)) by (apply Z.mul_le_mono_nonneg_l;lia).
   clear - XX Xb Xx B0 C0. lia.
Qed.
End Rest.
End lin3xy4_rest.
