From BusyCoq Require Individual62.
From L3 Require lin3e15_ucls lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick lin3e767_cross lin3e767_merge lin3e772_index lin3e772_merge lin3e773_lower lin3e773_retry lin3e774_inside lin3e774_merge lin3e774_residue lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e15_ucls lin3e20_asc lin3e20_zone lin3e38_sz lin3e41_tow lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e9_unit.AP lin3e570_row.rowIn.
From L3 Require Import lin3e772_index lin3e772_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e17_valb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e20_zone lin3e767_cross lin3e767_merge lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e772_index lin3e772_merge lin3e38_sz lin3e774_merge lin3e773_retry lin3e773_lower lin3e774_inside.
Local Open Scope Z_scope.
Lemma raw_merge P a b G i m :
 mergeB (S P) a b G (dtsN P)=Some (PEof P,i,m) -> merges P a b G i m.
Proof.
 intro M. split.
 - exact (proj1 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(lia)))).
 - intros g l r H. exact (proj2 (proj2 (mergeB_ok _ _ _ _ _ _ _ _ g l r M H))).
Qed.
Theorem train_merge d x s n Y gs Bs a b :
 let P:=dP d in let e:=ue (dcl d) in let G:=(sixGap P-e)%N in
 LvD d -> RegSz P -> trainPrice d x -> x mod mZ (dh d)=dc d ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros P e G D R [Pos [Max Good]] M Run C. fold P in Max,Good.
 destruct (Z_le_gt_dec (15*chargeAt P x) (112*scale P)) as [Small|Large].
 - destruct (merge_inside d x a b D R M C Pos (or_introl Small)) as (i & v & EM & Cost).
   exists a,b,G,i,v. exact (conj Run (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
 - destruct (Z_lt_ge_dec (chargeAt P x) (8*scale P+3*Z.of_nat P+12)) as [Low|High].
   + assert (U:middle P x) by (unfold middle;lia).
     destruct (middle_merge _ _ _ _ D R U (Good U) C) as (i & v & W).
     exists a,b,G,i,v. exact (conj Run W).
   + assert (B:retryPrice d x) by (split;[exact Pos|right;fold P;unfold scale in *;split;lia]).
     destruct (retry_merge _ _ _ _ _ _ _ _ _ D R B M Run C) as (j & m & H & i & v & W & EM & Cost).
     exists j,m,H,i,v. exact (conj W (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
Qed.
