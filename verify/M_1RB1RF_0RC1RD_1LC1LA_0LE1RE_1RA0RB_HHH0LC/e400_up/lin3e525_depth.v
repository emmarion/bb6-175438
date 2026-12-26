From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e221_next lin3e223_place lin3e224_margin lin3e227_relay lin3e255_depth lin3e525_bridge lin3e525_relay lin3e525_tick lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e224_margin lin3e221_next lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
From L3 Require Import lin3e525_tick lin3e255_depth lin3e221_next.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e525_bridge lin3e224_margin lin3e525_relay.
Local Open Scope nat_scope.
Fixpoint bills ka Q q z z' : Prop :=
 match q with
 | O=>z=z'
 | S p=>exists t, Rise (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z t /\
                   bills ka (S Q) p t z'
 end.
Definition FreeBlock q :=
 forall n Fb R Q z z' c,
 roomAt n (Q+q-1) -> bills (level n) Q q z z' -> freeAt n Fb R Q z c ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (Q+q) z' dst.
Lemma earlier_room n Q J : Q<=J -> roomAt n J -> roomAt n Q.
Proof. unfold roomAt,margin,smallIndex. lia. Qed.
Lemma bills_cut ka p q Q z z' :
 bills ka Q (p+q) z z' <->
 exists m, bills ka Q p z m /\ bills ka (Q+p) q m z'.
Proof.
 revert Q z. induction p as [|p IH];intros Q z.
 - rewrite Nat.add_0_r. cbn [bills Nat.add]. split;[intro H;exists z;auto|intros (m & -> & H);exact H].
 - replace (Q+S p) with (S Q+p) by lia. cbn [Nat.add bills].
   split.
   + intros (t & H & A). apply IH in A. destruct A as (m & B & C).
     exists m. split;[exists t;auto|exact C].
   + intros (m & (t & H & B) & C). exists t. split;[exact H|].
     apply IH. exists m;auto.
Qed.
Lemma block_one : FreeBlock 1.
Proof.
 intros n Fb R Q z z' c J (t & A & E) H. change (t=z') in E. subst t.
 replace (Q+1-1) with Q in J by lia. rewrite Nat.add_1_r.
 exact (free_step _ _ _ _ _ _ _ J H A).
Qed.
Theorem join_blocks p q : 1<=p -> 1<=q -> FreeBlock p -> FreeBlock q -> FreeBlock (p+q).
Proof.
 intros P Q0 A B n Fb R Q z z' c J U H.
 destruct (proj1 (bills_cut _ p q _ _ _) U) as (m & X & Y).
 destruct (A n Fb R Q _ _ c (earlier_room n (Q+p-1) (Q+(p+q)-1) ltac:(lia) J) X H) as (mid & V & M).
 rewrite Nat.add_assoc in J |- *.
 destruct (B n Fb R (Q+p) _ _ mid J Y M) as (dst & W & D).
 exists dst. exact (conj (progress_trans _ _ _ _ V W) D).
Qed.
Definition FreeDepthInv d := FreeBlock (turns d).
Theorem free_successor d : 3<=d -> FreeDepthInv d -> FreeDepthInv (S d).
Proof.
 intros D IH. unfold FreeDepthInv. rewrite double_turns by exact D.
 assert (P:1<=turns d) by (unfold turns;pose proof (Nat.pow_nonzero 2 (d-3) ltac:(lia));lia).
 exact (join_blocks _ _ P P IH IH).
Qed.
