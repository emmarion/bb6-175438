From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_scale lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e313_peel lin3e313_column lin3e313_entry.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition at_target (x:ldat*Z*nat) rows ss h Rt dst :=
 let '(d,r,n):=x in
 exists ds st t, skipn h rows=d::ds /\ skipn h ss=st::t /\
 entered d ds st t r Rt dst.
Definition trip h c dst := (h=0 /\ c=dst) \/ c -[tm]->+ dst.
Local Opaque next_cash entered due_here.
Theorem travel h (D:nat->ldat) ds st t z Q r top Rt c :
 let tail:=row_tail (S h) D ++ ds in let rows:=D 0::tail in
 let x:=target h D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform (S h) D -> transmit h D z Q r ->
 entered (D 0) tail st t r Rt c ->
 exists dst, trip h c dst /\ at_target x rows (st::t) h Rt dst.
Proof.
 revert D st t z Q r c. induction h as [|h IH];intros D st t z Q r c tail rows x L K T R X G U Start.
 - exists c. split;[left;auto|]. exists tail,st,t. exact (conj eq_refl (conj eq_refl Start)).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct U as (Full & Age & M & U).
   destruct (G 0 (Nat.lt_0_succ _)) as [W F].
   destruct (enter_next (D 0) (D 1) (row_tail (S h) D' ++ ds) st hi t z Q r top Rt c
      L K T R X W F Full M Start) as [A [mid [Path J]]].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r) mid
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     A (proj2 X) (fun i H=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H)) U J)
     as (dst & Path' & End).
   exists dst. split;[|exact End]. right. destruct Path' as [[_ <-]|P];[exact Path|].
   exact (progress_trans _ _ _ _ Path P).
Qed.
