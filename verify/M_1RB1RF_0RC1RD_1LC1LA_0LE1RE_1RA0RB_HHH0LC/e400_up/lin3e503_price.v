From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition part (y:N) i := y / 4^N.of_nat i mod 4.
Definition delta (l d:N) : Z :=
 ((3-Z.of_N d)*Z.of_N l - (if (2<=?d)%N then 1 else 0))%Z.
Fixpoint funds (y:N) (b:nat) (s:Z) (k:nat) : Z :=
 match k with
 | O => s
 | S i => (funds y b s i + delta (LpN (b+i)) (part y (S (b+i))))%Z
 end.
Definition solvent y b s k := forall i, (i<=k)%nat -> (0<=funds y b s i)%Z.
Fixpoint above_base (y:N) (b k:nat) : list ps :=
 match k with
 | O => []
 | S i => pairOf (part y (S (b+i))) :: above_base y b i
 end.
Lemma base_split y b k :
 lowW y (b+k)=above_base y b k ++ lowW y b.
Proof.
 induction k as [|i IH];[rewrite Nat.add_0_r;reflexivity|].
 rewrite Nat.add_succ_r. cbn [lowW above_base app]. rewrite IH. reflexivity.
Qed.
Lemma room_step y b s i :
 solvent y b s (S i) <-> solvent y b s i /\
 (0<=funds y b s i + delta (LpN (b+i)) (part y (S (b+i))))%Z.
Proof.
 split.
 - intro H. split;[intros j J;apply H;lia|exact (H (S i) (le_n _))].
 - intros [H F] j J. destruct (Nat.eq_dec j (S i)) as [->|D];[exact F|apply H;lia].
Qed.
Definition agrees y b s k (o:option (N*N)) :=
 match o with
 | None => ~solvent y b s k
 | Some (l,v) => solvent y b s k /\ l=LpN (b+k) /\ Z.of_N v=funds y b s k
 end.
Lemma one_charge y b s k o :
 agrees y b s k o ->
 agrees y b s (S k) (okG1 (pairOf (part y (S (b+k)))) o).
Proof.
 destruct o as [[l v]|].
 2:{ intros H G. exact (H (proj1 (proj1 (room_step _ _ _ _) G))). }
 intros (H & -> & V).
 pose proof (room_step y b s k) as C. cbn [funds] in C.
 pose proof (LpN_pos (b+k)) as P.
 assert (B:part y (S (b+k))<4) by (unfold part;apply N.mod_lt;lia).
 unfold agrees. cbn [funds]. rewrite Nat.add_succ_r,LpN_S.
 remember (part y (S (b+k))) as d.
 assert (D:d=0 \/ d=1 \/ d=2 \/ d=3) by lia.
 destruct D as [->|[->|[-> | ->]]];cbn [pairOf N.eqb Pos.eqb okG1 delta N.leb N.compare Pos.compare] in *.
 all: try change (delta (LpN (b+k)) 0) with (3*Z.of_N (LpN (b+k))-0)%Z in *.
 all: try change (delta (LpN (b+k)) 1) with (2*Z.of_N (LpN (b+k))-0)%Z in *.
 all: try change (delta (LpN (b+k)) 2) with (1*Z.of_N (LpN (b+k))-1)%Z in *.
 all: try change (delta (LpN (b+k)) 3) with (0*Z.of_N (LpN (b+k))-1)%Z in *.
 all: try (split;[apply C;split;[exact H|lia]|split;lia]).
 destruct (N.leb_spec 1 v);[split;[apply C;split;[exact H|lia]|split;lia]|].
 intro F. apply C in F. lia.
Qed.
Lemma full_pass y b s k w :
 okGS w=Some (LpN b,s) ->
 agrees y b (Z.of_N s) k (okGS (above_base y b k++w)).
Proof.
 intro E. induction k as [|k IH].
 - cbn [above_base app]. rewrite E. split.
   + intros i H. replace i with 0%nat by lia. cbn [funds]. lia.
   + rewrite Nat.add_0_r. auto.
 - exact (one_charge _ _ _ _ _ IH).
Qed.
Lemma enough_iff y b s k w :
 okGS w=Some (LpN b,s) ->
 (isS (okGS (above_base y b k++w))=true <-> solvent y b (Z.of_N s) k).
Proof.
 intro H. pose proof (full_pass y b s k w H) as A.
 clear H. destruct (okGS (above_base y b k++w)) as [[l v]|];cbn [isS agrees] in *.
 - split;[intro;exact (proj1 A)|reflexivity].
 - split;[discriminate|intro F;exact (False_rect _ (A F))].
Qed.
Lemma ordinary y b k w : okS w=okGS w ->
 okS (above_base y b k++w)=okGS (above_base y b k++w).
Proof.
 intro H. induction k as [|i IH];[exact H|].
 cbn [above_base app okS okGS]. rewrite IH.
 unfold pairOf. repeat destruct (_ =? _); destruct (okGS _) as [[l v]|];reflexivity.
Qed.
