From L3 Require Import c7_to_e531_head e115_to_e211_gate e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e485_to_e493_digits e508_to_e510_size
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
(* Obtain the landing and the following merge window together. *)
From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require lin3k_phi lin3s7_blk lin3e9_inv lin3e35_kap lin3e93_sweep.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e28_merge lin3e35_kap lin3e35_wok lin3e83_law lin3e92_wok lin3e92_crossz lin3e92_inv
 lin3e93_sweep lin3e485_value lin3e492_rem lin3e493_tail lin3e493_slack lin3e493_accept lin3e493_match lin3e493_land lin3e503_base lin3e508_dist
 lin3e508_bound lin3e508_sparse lin3e508_size lin3e508_value lin3e493_window lin3e493_word.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Definition contact k r :=
  let P:=PK k in
  LandP P (Z.to_N r) /\
  exists h, mwin true P (k+4) h
    (Z.to_N ((12*Z.of_nat P+16+4*(r mod mZ h)) mod 4^Z.of_nat (S (S h)))) = true.

(* Divisibility does not require a calculation with powers of 1021. *)
Lemma integral k i j : (1<=k)%nat -> (2<=j)%nat -> expOK i j ->
  exists q, 15*q=Yq k i j+320*p4 k-32.
Proof.
  intros K J E. destruct (Yq_form k i j J E) as (z & Z0 & _).
  assert (Y3 : (3 | Yq k i j)).
  { unfold Yq. repeat apply Z.divide_mul_l. exists 493. reflexivity. }
  destruct Y3 as [y Y]. pose proof (uK_l k K) as U.
  rewrite p4_eq. unfold uK in U.
  exists (2*z-y+20+64*Z.of_N (lK k)). lia.
Qed.

Lemma tiny k i j : (2<=j<=9)%nat -> (2*j+4<=i)%nat -> (2*i<=k+4*j)%nat ->
  RangeZ (PK k) (remT k i j) -> contact k (remT k i j).
Proof.
  intros J I H R. set (m:=(i-2*j)%nat). set (d:=(k-2*m)%nat).
  assert (E:(i=m+2*j)%nat) by (unfold m; lia).
  assert (D:(d+2*m=k)%nat) by (unfold d; lia).
  destruct (widths j d (supported j J)) as (q & p & F).
  pose proof (lin3e493_match.low_digits k i j d q p m (proj1 J) E ltac:(lia) (eq_sym D) F) as Y.
  cbv zeta in Y. split.
  - pose proof (prefix_accept k j d q p m F ltac:(lia) ltac:(lia) D) as W.
    cbv zeta in W. rewrite <-Y in W. assert (T:0<=remT k i j) by (destruct R;lia).
    apply (Wok_land _ _ _ _ W); rewrite Z2N.id by exact T; [reflexivity|exact R].
  - exists (k+q)%nat. rewrite Y.
    pose proof (proj1 F) as Q. pose proof (proj1 (proj2 (proj2 F))) as N.
    assert (L:length (digit p m)=(k+q)%nat)
      by (unfold digit;rewrite (plen _ _ _ _ _ _ F);cbn [length];lia).
    assert (G:NF (digit p m)).
    { unfold digit,body. apply NF_app. split;[exact N|apply altT_NF;repeat constructor]. }
    destruct (accept_body j d q p m [pB;pD] _ _ F ltac:(lia) eq_refl) as (l & s & O & _).
    destruct (proj1 (proj2 (proj2 (proj2 F)))) as (a & b & v & -> & _ & B).
    pose proof (proj1 (word_ready a b v m _ L G (proj1 (okS_ok _ _ _ O)) B)) as Ready.
    assert (K:(3<=k)%nat) by (clear - I H; lia).
    pose proof (pK_big k ltac:(lia)) as Size. unfold pK in Size. clear - K Q Size Ready.
    rewrite (flip k (k+q) _ ltac:(lia) ltac:(unfold PK;lia) Ready).
    apply read; [lia|lia|unfold PK;lia|exact Ready].
Qed.

Lemma sparse k i j m :
  (20<=k)%nat -> (2<=j<=m)%nat -> (i=m+2*j)%nat ->
  (8<=m)%nat -> (2*m<=k)%nat ->
  RangeZ (PK k) (remT k i j) -> contact k (remT k i j).
Proof.
  intros K J I M T [R U].
  assert (E:expOK i j) by (unfold expOK;lia).
  pose proof (rem_four k i j ltac:(lia) (proj1 J) E) as G.
  set (r:=remT k i j) in *. set (P:=PK k) in *. assert (B:0<=r) by lia.
  assert (V:Y1 P (Z.to_N r)=AP P+1-r).
  { unfold Y1. rewrite N2Z.inj_div,Z2N.id by exact B. change (Z.of_N 4) with 4.
    rewrite Z.mod_eq in G by lia. lia. }
  set (y:=Z.to_N (Y1 P (Z.to_N r))).
  assert (Y:Z.of_N y=AP P+1-r) by (unfold y; rewrite Z2N.id by lia; exact V).
  destruct (lin3e508_value.residue_total k i j m y K (proj1 J) I M T Y) as [X A].
  destruct (factor_fits k m j J) as (A1 & A2 & A3 & A4).
  assert (O:okW (lowW y P)).
  { clear - X A1 A2 A3 A4 A M K T. replace P with (S (P-1)) by (unfold P,PK;lia).
    exact (sparse_credit y (2*m) k (8*m+12) (87*factorY m j-32) (30*factorY m j+320)
      (P-1) ltac:(lia) ltac:(lia) (shift_bound m M)
      (full_bound k (8*m+12) ltac:(lia) ltac:(lia)) A1 A2 A3 A4 X A). }
  split.
  - clear - P r R U G B V y Y X M O. destruct (residue_floor y (keep15 y 2 (2*m) (-32) ltac:(lia) X)) as [D F].
    split; [apply N2Z.inj; rewrite N2Z.inj_mod,Z2N.id by exact B; exact G|].
    split; [apply N2Z.inj_le; rewrite Z2N.id by exact B; exact R|].
    fold P. split;[lia|]. split;[lia|]. split;[rewrite V,<-Y; exact D|].
    set (u:=lowW (y/4) (P-1)).
    assert (W:lowW y P=u++[pD]).
    { replace P with (P-1+1)%nat at 1 by (unfold P,PK;lia).
      rewrite lowW_app. change (lowW y 1) with [pairOf (part y 1)].
      rewrite F. reflexivity. }
    exists u,pD. split;[exact W|]. split;[right;reflexivity|].
    rewrite W in O. split;[exact O|].
    exact (improve u [pD] (outP pD) eq_refl eq_refl ltac:(vm_compute;split;congruence) (NF_lowW _ _) O).
  - clear - K J E I M T O X A3 A4 A Y. set (h:=(k+(8*m+11))%nat). exists h.
    assert (W:(S h=k+(8*m+12))%nat) by (unfold h;lia).
    assert (F:(2*(k+4)+h+2<=P)%nat)
      by (pose proof (pK_big k ltac:(lia));unfold P,pK,PK in *;clear - H K W T;lia).
    destruct (integral k i j ltac:(lia) (proj1 J) E) as (q & Q).
    rewrite (splitY k i m j (proj1 J) I) in Q.
    replace ((87+30*p4 k)*factorY m j+320*p4 k-32)
      with (87*factorY m j-32+p4 k*(30*factorY m j+320)) in Q by ring.
    destruct A as [z A]. rewrite <-W,quad_step in A4. clear J I E.
    assert (V0:0<=q /\ 4*q+28<p4 h).
    { pose proof (quad_le 6 h ltac:(clear - K W;lia)) as H.
      change (p4 6) with 4096 in H. clear - H A3 A4 Q; lia. }
    set (x:=Z.to_N q). assert (Vx:Z.of_N x=q) by (unfold x; rewrite Z2N.id by (clear - V0;lia); reflexivity).
    rewrite <-Q,<-W,p4_eq in A. fold (mZ h) in A.
    assert (D:Z.of_N y mod mZ h=Z.of_N x).
    { rewrite (cancel15 h (Z.of_N x) (Z.of_N y) (-z)) by (clear - Vx A;ring_simplify;lia).
      clear - V0 Vx. apply Z.mod_small. unfold mZ. rewrite <-p4_eq,quad_step. lia. }
    assert (S0:(4*x+28<4^N.of_nat h)%N).
    { apply N2Z.inj_lt. rewrite N2Z.inj_add,N2Z.inj_mul,lin3e485_value.radix,<-p4_eq.
      change (4*Z.of_N x+28<p4 h). clear - V0 Vx. lia. }
    assert (Ready:ready h x).
    { split;[exact (lin3e509_amount.reduced_word y x h (2*m) X ltac:(clear - T M W;lia) D)|].
      split.
      + pose proof (short_word P h _ ltac:(clear - F;lia) O) as L. rewrite lowW_mod in L.
        replace (y mod 4^N.of_nat (S h))%N with x in L;[exact L|].
        apply N2Z.inj. rewrite N2Z.inj_mod,radix. symmetry. exact D.
      + split;[rewrite !pow4_S;clear - S0;lia|rewrite N.div_small by exact S0;discriminate]. }
    assert (A0:r mod mZ h=(AP P+1-Z.of_N x) mod mZ h).
    { rewrite <-D. rewrite Zminus_mod_idemp_r. replace (AP P+1-Z.of_N y) with r by (clear - Y;lia). reflexivity. }
    rewrite A0. clear - K F W Ready. unfold P. rewrite (flip k h _ ltac:(lia) ltac:(fold P;lia) Ready).
    apply read;[lia|unfold h;lia|exact F|exact Ready].
Qed.

Theorem lower_window k i j :
  (4<=k)%nat -> (2<=j)%nat -> (2*j+4<=i<=12*k)%nat -> (j<=9 \/ 3*j<=i)%nat ->
  contact k (remT k i j).
Proof.
  intros K J I L. destruct (early_data k i j K J I) as (E & R & C & B).
  destruct (le_dec (2*i) (k+4*j)) as [D|D].
  - destruct (le_dec j 9) as [g|g]; [apply tiny; [lia|lia|exact D|exact R]|].
    apply (sparse k i j (i-2*j)); try exact R; clear - K J I L D g;lia.
  - pose proof (enough_exponent k i j J ltac:(lia)) as H.
    split.
    + exact (proj2 (land_tok k ltac:(lia) i j _ J (valOKh_valOK k ltac:(lia) i j H) C E)).
    + exists (hK k). rewrite (remT_resH k ltac:(lia) i j J H). exact (lin3e493_word.mwin_K k ltac:(lia)).
Qed.
