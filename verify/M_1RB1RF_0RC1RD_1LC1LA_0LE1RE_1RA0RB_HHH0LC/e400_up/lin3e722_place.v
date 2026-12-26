From L3 Require lin3e105_skel lin3e20_zone lin3e223_place lin3e227_upper lin3e27_merge lin3e35_kap lin3e38_sz lin3e42_fast lin3e507_seq lin3e548_cut lin3e668_law lin3e720_law lin3e722_cap lin3e722_gap lin3e722_price lin3e93_sweep lin3e9_inv lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e38_sz lin3e105_skel lin3e223_place lin3e227_upper lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e548_cut lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e507_seq lin3e668_law lin3e720_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay finalCall.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4.
From L3 Require Import lin3e722_gap lin3e93_sweep.
Local Open Scope Z_scope.
Definition priceA P g := p4 P<=Z.of_N g<=p4 (Pnx P) /\ rN g=1%nat.
Lemma good_fee P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 priceA P (Z.to_N (gz G+4*c-KR P-tollL P)).
Proof.
 intros R D (B & U & Digit) (C & V & _) G.
 pose proof (proj1 R) as L.
 pose proof (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 pose proof (og_digit P R D) as E.
 pose proof (paid_space P ltac:(pose proof (proj1 L);lia)) as T.
 pose proof (A_big P L).
 unfold priceA,gz,tollL. rewrite (KR_R _ L),(UK_R _ L). unfold G. rewrite (Z2N.id _ J).
 rewrite p4_eq in T|-*. split;[lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z D].
 pose proof (f_equal Z.of_nat D) as F. rewrite Nat2Z.inj_mul in F.
 change (Z.of_nat 4) with 4 in F. lia.
Qed.
Theorem placement k C :
 (7<=k)%nat -> lin3e548_cut.firstOver k C -> (12<=C)%nat -> (C mod 4=3)%nat ->
 priceA (upperP k) (placed k (S (finalCall C))).
Proof.
 intros K F L H. destruct (three_prices k C K F L H) as (_ & B & D).
 unfold placed,lin3e507_seq.fee. apply good_fee.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2)%nat. unfold upperP,Pnx. lia.
 - exact B.
 - exact D.
Qed.
