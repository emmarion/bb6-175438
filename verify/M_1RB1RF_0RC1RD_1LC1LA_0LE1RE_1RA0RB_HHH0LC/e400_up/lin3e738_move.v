From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e20_zone lin3e41_tow lin3e42_fast lin3e551_read lin3e608_fold lin3e727_object lin3e729_slots lin3e731_render lin3e734_pair lin3e734_prices lin3e734_slots lin3e737_ramp lin3e737_slots lin3e738_exact lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e42_fast lin3e96_ind lin3e608_fold.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e136_foldv lin3e731_render.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e734_pair lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices lin3e729_slots lin3e734_slots lin3e727_object lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque Aword Bword.
From L3 Require Import lin3e551_read lin3e737_slots lin3e737_ramp lin3e738_exact.
Local Open Scope nat_scope.
Lemma exact_den d v T :
 den (slotRuns (dP d) v T) 0inf=itemsV (fieldItems d v []) (den T 0inf).
Proof.
 unfold slotRuns,fieldItems.
 destruct v as [[[j g] [a|]] [b|]];
   cbn [trailRuns den];rewrite ?Aword_exact;try rewrite Bword_exact;try reflexivity.
 unfold runsA. rewrite Bword_exact. reflexivity.
Qed.
Theorem sweep_exact n d r b q w T c :
 let P:=dP d in
 exactTen d r 3 w -> RegA P -> P mod 4=0 -> paidWindow d r 3 ->
 stagedRoom b P q -> scanning n b false P q (slotRuns P (visible w) T) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1+1) true (Pnx P) (overSlots P q) T dst.
Proof.
 intros P Fields R M Pay Room (s & W & G & t & H & A & ->).
 destruct (staged_return d r 3 b q s eq_refl R M Pay Room H) as (a & F & V).
 destruct (sweep_lawCV _ _ _ (V []) W G A (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep0 & Path & _).
 unfold counted,P. rewrite exact_den. unfold exactTen in Fields. rewrite Fields.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. exact (conj F (conj Rep0 eq_refl)).
Qed.
