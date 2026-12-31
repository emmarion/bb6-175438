From L3 Require Import e33_to_e509_amount landing lin3e94_trunc e35_to_e702_origin e508_to_e510_size e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range e9_to_e16_pi.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3e93_sweep.
Import lin3e9_unit lin3e35_kap lin3e35_wok lin3e35_hcr lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e508_size.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

(* Put m = i - 2j. For j <= 2m+1 the rest V of the price is known modulo 4^(k+12m+14): 15 V is the amount less 32, and the amount is smaller than that modulus. *)
Lemma sparse k i j m : (2<=j<=2*m+1)%nat -> (i=m+2*j)%nat -> (2<=m)%nat -> (2*m<=k)%nat ->
  6<=remT k i j<=AP (PK k)+1 -> Lands (PK k) (remT k i j).
Proof.
  intros J I M T R. pose proof (pK_big k) as Pb. unfold pK in Pb.
  destruct (lin3e492_rem.landing_digits k i j (k+(12*m+14)) ltac:(lia) ltac:(lia) ltac:(unfold expOK;lia)) as [b B].
  rewrite (splitY k i m j (proj1 J) I) in B. pose proof (factor_fits k m j J) as A. cbv zeta in A. set (x:=factorY m j) in *. set (M0:=p4 (k+(12*m+14))) in *.
  assert (X:exists f,x=16*(1024*f) /\ 1<=f).
  { exists (1479*1021^Z.of_nat (j-2)*p4 (2*m-2)). pose proof (lin3e93_sweep.four_pos (2*m-2)). pose proof (Z.pow_pos_nonneg 1021 (Z.of_nat (j-2)) ltac:(lia) ltac:(lia)).
    split;[|nia]. unfold x,factorY. replace (2*m+5)%nat with (7+(2*m-2))%nat by lia. rewrite lin3e93_sweep.p4plus. change (p4 7) with 16384. ring. }
  destruct X as (f & X & F).
  pose proof (P_l k) as Pl. pose proof (lK_Z k ltac:(lia)) as Lk. rewrite <-p4_eq in Lk.
  set (P:=PK k) in *. set (r:=remT k i j) in *. set (y:=p4 k) in *.
  assert (M1:exists u,M0=16*u) by (exists (p4 (k+(12*m+12)));unfold M0;replace (k+(12*m+14))%nat with (2+(k+(12*m+12)))%nat by lia;rewrite lin3e93_sweep.p4plus;reflexivity).
  assert (Y:exists v,y=16*v) by (exists (p4 (k-2));unfold y;replace k with (2+(k-2))%nat at 1 by lia;rewrite lin3e93_sweep.p4plus;reflexivity).
  pose proof (lin3e93_sweep.four_pos k) as Y0. fold y in Y0. pose proof (lin3e93_sweep.four_pos (k+(12*m+14))) as M2. fold M0 in M2.
  assert (Fy:y<=f*y) by (pose proof (Z.mul_le_mono_nonneg_r 1 f y ltac:(lia) F);lia).
  assert (Q:0<=M0*b).
  { apply Z.mul_nonneg_nonneg;[lia|]. destruct (Z_lt_le_dec b 0) as [N|N];[|exact N]. pose proof (Z.mul_le_mono_nonneg_l b (-1) M0 ltac:(lia) ltac:(lia)). lia. }
  assert (V:3*Z.of_nat P+1<=AP P+1-r) by lia.
  assert (V16:(AP P+1-r) mod 16=0) by (destruct M1 as (u & ->);destruct Y as (v & Y);rewrite X,Y in B;lia).
  assert (O:r mod 4=1) by (exact (lin3e492_rem.rem_four k i j ltac:(lia) ltac:(unfold expOK;lia))).
  split;[lia|]. split;[lia|]. unfold room. rewrite O. split;[lia|]. intro. lia.
Qed.

(* The outgoing token already pays for the gap. The index only
   decides which argument reads the landing, even beyond the early range. *)
Definition window_at k i j :=
  valOK k i j \/ (2*j+2<=i /\ 5*j<=2*i+1)%nat.
Theorem lower_window k i j :
  (3<=k)%nat -> (2<=j)%nat -> window_at k i j -> capK k<=tokJ k i j ->
  Lands (PK k) (remT k i j).
Proof.
  intros K J I C.
  assert (A:valOK k i j \/ (2*j+2<=i /\ 5*j<=2*i+1 /\ 2*i<=k+4*j)%nat).
  { unfold window_at,valOK,hK in *. destruct (Nat.odd k);lia. }
  destruct A as [V|L].
  - exact (lin3e94_trunc.lands_at k K i j V C).
  - apply (sparse k i j (i-2*j));[lia|lia|lia|lia|].
    exact (remT_range k K i j ltac:(unfold expOK;lia) C).
Qed.
