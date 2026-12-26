From BusyCoq Require TM.
From L3 Require lin3e17_valb lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e27_merge lin3e35_size lin3e28_free lin3e212_cost lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_merge lin3e475_shift lin3e475_merge lin3e487_window lin3e480_prices lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem merge_low ka i l Xs w r s n :
 (10<=ka)%nat -> (10<=i)%nat -> (2*i<=ka+10)%nat -> bandR ka i 3=true ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i 3 in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i 3 rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros B Inx J A W P t T Hs U Hb. assert (K:(3<=ka)%nat) by lia.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;lia).
 destruct (mergeB_trail true P (ka+4) (ka+7) s n (KR P) t (remT ka i 3 mod mZ (ka+7)) Hs Hb U S1 S3
    eq_refl ltac:(rewrite ED;exact (third_window ka i B Inx J)))
   as (q & rho & m & EM & EP & OG & PE).
 cbv zeta in EP,PE. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;lia). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:(lia)) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidM,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + split;[exact OG|]. rewrite p4_eq. split.
     * exact (merge_floor P (szPL ka 0 K) t T).
     * pose proof (PZ ka K). pose proof (lZ ka K).
       apply (ceiling P (szPL ka 0 K) t);[unfold P,PK;lia|lia].
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
Theorem merge_all ka i l Xs w r s n :
 (6<=ka)%nat -> (10<=i<=2*ka)%nat ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i 3 in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidM ka i 3 rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J W.
 assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (early_price ka i 3 K ltac:(lia) (proj2 J) ltac:(unfold expZ;lia))) as A.
 destruct (le_dec (2*i) (ka+10)) as [B|B].
 - exact (merge_low ka i l Xs w r s n ltac:(lia) ltac:(lia) B A W).
 - set (a:=(i-i8K ka 0)%nat).
   assert (E:i=i8K ka a).
   { unfold a,i8K,i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
   rewrite E in A |- *. destruct a as [|a].
   + exact (merge_zero ka l Xs w r s n H A W).
   + exact (regular_merge ka _ 3 l Xs w r s n H ltac:(lia)
       (proj2 (guard_offset ka (S a)) ltac:(lia)) A W).
Qed.
