From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_tow lin3e42_fast lin3e584_plan lin3e584_row lin3e615_edit lin3e617_path lin3e623_detail lin3e626_kind lin3e630_paid lin3e638_slots lin3e684_depth lin3e687_range lin3e688_leaf lin3e689_next lin3e91_chain lin3i14_e606_gate lin3i14_e626_kind lin3i14_e629_move lin3i14_e638_origin lin3i14_e688_law lin3i14_e762_size lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop lin3e584_plan lin3e91_chain lin3i14_e606_gate lin3e615_edit lin3e623_detail lin3e617_path lin3e584_row lin3e41_tow lin3e689_next lin3e688_leaf lin3i14_e688_law lin3e687_range.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e42_fast lin3i14_e629_move lin3i14_e638_origin lin3e684_depth.
Import ListNotations.
From L3 Require Import lin3i14_e762_size lin3e630_paid lin3e638_slots.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque altitude amount profile rowClock lin3e20_zone.Pnx sendAt paidRows dP.
Definition atPaid n bare q rho z dst :=
 let k:=level n in let e:=altitude k (S z) in
 let s:=nextKind (Swept bare) rho in let p:=nextSize (Swept bare) q e rho in
 exists D digit,length D=S (S (S z)) /\ due D 3 /\
 postShort n D (profile k (S z)) (amount k (S z)) s p digit (k-1) dst.
Theorem shifted_start n bare q gd rho src z :
 let k:=level n in
 LevelInv n bare q gd rho src -> z+7<=k -> fitsDepth k z bare q gd ->
 exists dst,src -[tm]->+ dst /\ atPaid n bare q rho z dst.
Proof.
 intros k A L G. assert (K:7<=k) by lia.
 destruct (depth_merge n bare q gd rho src z A L G)
   as (s & Run & R & v & D & x & Rear & B & X & Len & Due & H & Gap & Pending).
 destruct (ready_at_depth k z bare q gd v x K L X G B) as (Armed & Hit & Space).
 destruct (detailed_request n (Fb1R (S n)) R D (profile k (S z)) (rowClock k z) (sendAt k z v)
    s x (altitude k (S z)) (atPrice k z) K X H Pending Due Armed Gap Hit Space)
    as (row & c & Move & W & O & N & T).
 rewrite swept_transition in Rear.
 pose proof (shifted_budget k z bare q gd rho L G) as Size.
 assert (Reg:RegA (dP (profile k (S z)))) by (rewrite price_at;apply regA_PL;lia).
 destruct (next_visit n D _ _ 2 row _ _ (altitude k (S z)) c R x K X H Reg (proj1 Size) Rear W N)
   as (digit & a & Rt & u & dst & Dig & Low & Date & Tail & _ & Pay & Path & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ Move Path))|].
 unfold atPaid. fold k. exists D,digit. split;[exact Len|]. split;[exact Due|].
 unfold postShort. replace (S (k-1)) with k by lia. split;[exact Size|]. split;[exact Low|].
 exists Rt,u,(paidRows u row). split;[exact Tail|]. split;[exact Pay|].
 rewrite clock_child in Armed,O,End. split;[|exact End].
 pose proof (armed_present _ (amount k (S z)) _ _ Armed) as Z0.
 exact (after_payment _ _ 3 _ row u _ Reg (proj1 (proj1 (proj1 (proj2 (proj2 Armed)))))
    eq_refl Z0 O T Pay).
Qed.
