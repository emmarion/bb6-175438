From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e92_inv lin3e220_choice lin3e221_blocks lin3e221_place lin3e221_full lin3e449_law lin3e448_cross lin3e223_token lin3e223_place lin3e450_choice lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition after_wide ka i t w l r :=
 walkS l (blocks ka i t) (N.of_nat (5+countM ka i (2+t))) (frozenM ka i t w r).
Theorem wide_overflow ka i t w l r :
 let q:=sizeM ka in let j:=2+t in let z:=upperP ka in
 3<=ka -> valOKh ka i j -> wide_band ka i j -> arrival_data ka i t ->
 (2*p4 z<=Z.of_nat w)%Z ->
 atJ q (signedM ka i j w)=0%N /\
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\
 sufficient ka (countM ka i j) /\
 before_merge ka i t w l r -[tm]->+ after_wide ka i t w l r.
Proof.
 intros q j z K V Band (Y & S1 & U & D) W.
 assert (N0:5<=q) by (unfold q,sizeM,PEof,PK;lia).
 assert (Z0:S q<=z) by (unfold z;rewrite (proj1 (sizes_upper ka));unfold q in *;lia).
 pose proof (compare_p4 6 z ltac:(lia)) as L. change (4096<=p4 z)%Z in L.
 assert (W0:4100<=w) by (clear -L W;lia).
 destruct (wide_merge ka i j l (blocks ka i t) w r _ _ K ltac:(unfold j;lia)
   V Band W0 Y S1 U D) as (rho & m & M & R).
 pose proof (wide_ample ka i j rho m w z N0 Z0 M W) as A.
 destruct (wide_choice ka i j rho m w l (blocks ka i t) 0 r M ltac:(lia))
   as (Q & _ & _ & Zero & T).
 destruct (T ltac:(clear -A L;lia)) as [B X].
 split;[apply Zero;unfold signedM in A;lia|]. split;[lia|].
 split;[exact (carry_funds ka i j K Y)|].
 exact (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X)).
Qed.
