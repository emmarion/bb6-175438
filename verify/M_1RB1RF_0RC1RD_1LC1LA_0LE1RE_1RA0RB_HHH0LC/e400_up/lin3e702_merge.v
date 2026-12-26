From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e92_inv lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e35_wok lin3e220_merge lin3e17_valb lin3e701_low lin3e701_range lin3e702_range lin3e702_origin lin3e702_cancel lin3e702_trail.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paidLow ka i j rho n :=
 (rho<LpN (sizeM ka))%N /\
 Z.of_N (demand (PK ka) rho)=billM ka i j /\
 3*Z.of_N rho+Z.of_N n+3=gainM ka i j.
Theorem lower_merge ka i j l Xs w r s n :
 (3<=ka)%nat -> (2<=j)%nat -> valOKh ka i j -> shiftedBand ka i j ->
 (4100<=w)%nat ->
 let P:=PK ka in let t:=remT ka i j in
 0<=t -> (s<=2*LpN (S P))%N -> 3*Z.of_N s+Z.of_N n=KR P-3*t ->
 Z.of_N (bOf (S P) s)=KR P-4*t ->
 exists rho m, paidLow ka i j rho m /\
 Arr l Xs P s n (6*LpN P-4) (trainS P (N.of_nat w) r) -[tm]->+
 mergedM ka l Xs w r rho m.
Proof.
 intros K J V A W P t T Hs U Hb.
 unfold shiftedBand,deficit in A. cbv zeta in A. fold P t in A.
 pose proof (low_D0 ka K) as ED. fold P in ED.
 pose proof (branch_low ka s t K Hs Hb (proj1 A) ltac:(fold P;lia)) as S1.
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) false)+Z.of_N (6*LpN P-6)+4*t<=6*4^Z.of_nat P).
 { rewrite ED, !Nat2Z.inj_succ, !Z.pow_succ_r by lia. lia. }
 destruct (lower_trail true P (ka+4) (hK ka) s n (KR P) t (clK ka) Hs Hb U S1 S3
    (remT_resH ka K i j J V) ltac:(rewrite ED;exact (low_window ka K)))
   as (q & rho & m & EM & EP & OG & PE).
 cbv zeta in EP,PE,OG.
 assert (P1:(1<=P)%nat) by (unfold P,PK;lia).
 rewrite same_OG in OG by exact P1. rewrite same_PE in PE by exact P1. replace (2*S P+2)%nat with (PEof P) in EP by (unfold PEof;lia). subst q.
 destruct (lin3e17_valb.mergeB_ok (S P) s n _ _ _ rho m (N.of_nat w) (ls l (btoks Xs)) r
    EM ltac:(lia)) as (_ & I & Run).
 exists rho,m. split.
 - unfold paidLow,billM,sizeM,gainM. fold P t. split;[exact I|]. split.
   + unfold demand,lin3e212_merge.debit.
     rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
     rewrite N.sub_diag,PE. reflexivity.
   + exact OG.
 - replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Run by lia. exact Run.
Qed.
