From L3 Require Import e22_aend_to_aend e15_to_e17_bval e115_to_e211_gate e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e481_to_e597_fixed e485_to_e493_digits e508_to_e510_size
 e72_climb_to_climb e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi.
(* Obtain the landing and the following merge window together. *)
From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require lin3k_phi lin3s7_blk lin3e9_inv lin3e35_kap lin3e93_sweep.
Import lin3e15_cross lin3e15_ucls lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e28_merge lin3e35_kap lin3e35_wok lin3e83_law lin3e92_crossz lin3e92_inv
 lin3e93_sweep lin3e485_value lin3e492_rem lin3e493_match lin3e508_dist
 lin3e508_bound lin3e510_spans lin3e508_size lin3e508_value lin3e493_window lin3e493_word.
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
  intros K J E. destruct (lin3e105_model.Yq_shape k i j E) as (z & Z0 & _).
  pose proof (uK_l k K) as U. rewrite p4_eq. unfold uK in U.
  exists (4*z+20+64*Z.of_N (lK k)). lia.
Qed.

(* Put m = i - 2j. For j <= 2m+1 the window of width k+12m+14
   contains the full low amount. Already at m=2, its 2m+3 trailing
   digits provide enough clearance for the intervening positions. *)
Lemma sparse k i j m :
  (2<=j<=2*m+1)%nat -> (i=m+2*j)%nat -> (2<=m)%nat -> (2*m<=k)%nat ->
  RangeZ (PK k) (remT k i j) -> contact k (remT k i j).
Proof.
  intros J I M T [R U]. assert (K:(4<=k)%nat) by lia.
  assert (E:expOK i j) by (unfold expOK;lia).
  pose proof (rem_four k i j ltac:(lia) (proj1 J) E) as G.
  set (r:=remT k i j) in *. set (P:=PK k) in *. assert (B:0<=r) by lia.
  assert (V:Y1 P (Z.to_N r)=AP P+1-r).
  { unfold Y1. rewrite N2Z.inj_div,Z2N.id by exact B. change (Z.of_N 4) with 4.
    rewrite Z.mod_eq in G by lia. lia. }
  set (y:=Z.to_N (Y1 P (Z.to_N r))).
  assert (Y:Z.of_N y=AP P+1-r) by (unfold y; rewrite Z2N.id by lia; exact V).
  destruct (lin3e508_value.residue_total k i j m y (proj1 J) I M T Y) as [X A].
  destruct (factor_fits k m j J) as (A1 & A2 & A3 & A4).
  assert (O:okW (lowW y P)).
  { clear - X A1 A2 A3 A4 A M K T.
    set (a:=87*factorY m j-32) in *. set (b:=30*factorY m j+320) in *.
    set (d:=(12*m+14)%nat) in *.
    apply (room_ok y (k+d-1)).
    - apply (one_credit y 6 (2*m+3) k d (-32) a); [vm_compute;reflexivity|lia|unfold d;lia|right;exact (shift_bound m M)|exact X|left;lia|..].
      + pose proof (quad_pos d). lia.
      + exact A2.
      + apply (shrink15 y k (k+d) a b);[lia|exact A].
    - intros n Hn. apply (large_step y n (k+d) (a+p4 k*b));try assumption.
      + lia.
      + pose proof (full_bound k d ltac:(lia) ltac:(unfold d;lia)). unfold P in Hn. lia.
      + left;lia.
      + pose proof (quad_pos (k+d));lia. }
  split.
  - clear - P r R U G B V y Y X M O.
    assert (D:Z.of_N y mod 4=0).
    { change 4 with (Z.of_N (4^N.of_nat 1)). rewrite <-N2Z.inj_mod,(lowest_eq y _ _ 1 X) by lia. reflexivity. }
    set (u:=lowW (y/4) (P-1)).
    assert (W:lowW y P=u++[pD]).
    { replace P with (P-1+1)%nat at 1 by (unfold P,PK;lia).
      rewrite lowW_app,(lowW_mod y 1),(lowest_eq y _ _ 2 X) by lia. reflexivity. }
    assert (L:length u=(P-1)%nat) by apply lowW_length.
    unfold LandP, first_prefix, first_bit. fold P. fold y.
    replace (firstn (P-1) (lowW y P)) with u by
      (rewrite W, <-L, firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r; reflexivity).
    refine (land_low (uc110 pD) P (Z.to_N r) y u [pD] _ _ _ _ W eq_refl eq_refl _ _ _).
    + apply N2Z.inj. rewrite N2Z.inj_mod,Z2N.id by exact B. exact G.
    + apply N2Z.inj_le. rewrite Z2N.id by exact B. unfold RloN in R. unfold RloG. change (ub (uc110 pD)) with 1%N. lia.
    + apply N2Z.inj. rewrite N2Z.inj_mod. exact D.
    + apply N2Z.inj_lt. rewrite N2Z.inj_mul,N2Z.inj_pow,nat_N_Z.
      change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. fold P in U. lia.
    + change (uD (uc110 pD)) with 0. lia.
    + rewrite W in O. exact (okW_okG _ O).
    + rewrite W in O. exact (okG_swap u [pD] (outP pD) (NF_lowW _ _) (okW_okG _ O) ltac:(vm_compute;split;congruence)).
  - clear - K J E I M T O X A3 A4 A Y. set (h:=(k+(12*m+13))%nat). exists h.
    assert (W:(S h=k+(12*m+14))%nat) by (unfold h;lia).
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
    assert (D0:(y mod 4^N.of_nat (S h))%N=x)
      by (apply N2Z.inj;rewrite N2Z.inj_mod,radix;exact D).
    assert (Ready:ready h x).
    { split.
      - change (x mod 4^N.of_nat 3=32)%N.
        rewrite <-D0,lin3e72_word.mod_pow_le,(lowest_eq y _ _ 3 X) by (clear - M W;lia). reflexivity.
      - split.
        + pose proof (lin3e22_climb.short_word P h _ ltac:(clear - F;lia) O) as L.
          rewrite lowW_mod,D0 in L. exact L.
        + split;[rewrite !pow4_S;clear - S0;lia|rewrite N.div_small by exact S0;discriminate]. }
    assert (A0:r mod mZ h=(AP P+1-Z.of_N x) mod mZ h).
    { rewrite <-D. rewrite Zminus_mod_idemp_r. replace (AP P+1-Z.of_N y) with r by (clear - Y;lia). reflexivity. }
    rewrite A0. clear - K F W Ready. unfold P. rewrite (flip k h _ ltac:(lia) ltac:(fold P;lia) Ready).
    apply read;[lia|unfold h;lia|exact F|exact Ready].
Qed.

(* The outgoing token already pays for the gap. The index only
   determines which window reads it, even beyond the early range. *)
Definition window_at k i j :=
  valOK k i j \/ (2*j+2<=i /\ 5*j<=2*i+1)%nat.
Theorem lower_window k i j :
  (3<=k)%nat -> (2<=j)%nat -> window_at k i j -> capK k<=tokJ k i j ->
  contact k (remT k i j).
Proof.
  intros K J I C.
  assert (A:valOK k i j \/ (2*j+2<=i /\ 5*j<=2*i+1 /\ 2*i<=k+4*j)%nat).
  { unfold window_at,valOK,hK in *. destruct (Nat.odd k);lia. }
  destruct A as [V|L].
  - split.
    + pose proof (tok_div3 k K i j J (valOKh_exp k K i j V)).
      exact (proj2 (land_tok k K i j (remT k i j) J V C ltac:(lia))).
    + exists (hK k). rewrite (remT_resH k K i j J V). exact (mwin_K k K).
  - apply (sparse k i j (i-2*j));[lia|lia|lia|lia|].
    exact (remT_range k K i j J ltac:(unfold expOK;lia) C).
Qed.
