From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e617_path.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3e550_first lin3b2_rle lin3e570_row lin3e537_cross lin3e635_stream lin3e634_seed lin3e636_ports lin3e637_credit lin3e637_depth lin3e637_iterate lin3e636_base lin3e638_origin lin3e638_launch.
Import ListNotations.
From L3 Require Import lin3e762_clock.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude amount deepState deepDate finalPrice fundedRows.
Definition shiftedFunds z k D b m :=
 let d:=profile k (S z) in let r:=amount k (S z) in let u:=next_input d r 3 in
 let j:=parent_age 3 (horizon b m) in
 b<k /\ 1<=m /\ (exists x,firstPrice k x /\ clockAt D j<=x) /\ due D j /\
 through_age d r 3 (horizon b m) /\ loneAdmission (profile k (S (S z))) u /\
 fundedRows (profile k) (S (S z)) u b m.
Definition shiftedResult z n D b m s p c :=
 let k:=level n in let d:=profile k (S z) in let r:=amount k (S z) in let u:=next_input d r 3 in
 let f:=profile k (S (S z)+b) in let a:=finalPrice (profile k) (S (S z)) u b in
 let B:=deepState (profile k) (S (S z)) u b (phaseStart n D d r) in
 let Q:=deepDate b (shiftedDate (visitDate D) 3) in
 (forall j,Q j+5+512*4^z=256*(4^(z+S b)*(j+4))) /\
 visits n (5+z+b) Q (dP f) (rowIn f a) m B /\
 exists s' p' Rt w dst,pathWidth (profile k) (S z) (S b) s p s' p' /\
 suffix s' p'=den Rt 0inf /\ readyChild f a s' p' (k-1-b) w /\
 c -[tm]->+ dst /\ B Rt 1 w dst.
Theorem shifted_depth z n D s p rho c b m :
 let k:=level n in
 7<=k -> length D=S (S (S z)) ->
 postShort n D (profile k (S z)) (amount k (S z)) s p rho (k-1) c ->
 shiftedFunds z k D b m -> shiftedResult z n D b m s p c.
Proof.
 intros k K Len H (I & M & (x & X & Limit) & Due & F & Price & More).
 set (d:=profile k (S z)). set (r:=amount k (S z)). set (u:=next_input d r 3).
 assert (G:RegA (dP d)) by exact (regA_PL k (4+S z) ltac:(lia)).
 assert (RC:RegA (Pnx (dP d))) by exact (regA_PL k (S (4+S z)) ltac:(lia)).
 destruct (launch_child n D d r s p rho (k-1) c (profile k (S (S z))) (horizon b m) x
    K X Limit Due (horizon_min _ _ M) F G (profile_next k (S z)) RC Price H)
   as (V & R & t & mid & E & Start & Path & A).
 rewrite Len in V.
 replace (k-1) with (b+(k-1-b)) in Start by lia.
 destruct (depth_run n (profile k) (S (S z)) u b m (5+z) (shiftedDate (visitDate D) 3)
    (phaseStart n D d r) _ _ (k-1-b) R t mid M More V Start E A)
   as (End & s' & p' & Rt & w & dst & Steps & Tail & Z0 & Run & _ & Last).
 split;[intro j;exact (shifted_date D z b j Len)|]. split;[exact End|].
 exists s',p',Rt,w,dst. destruct H as (_ & Digit & _).
 exact (conj (width_both (profile k) (S z) b s p rho _ _ Digit Steps) (conj Tail
   (conj Z0 (conj (progress_evstep_trans _ _ _ _ Path Run) Last)))).
Qed.
