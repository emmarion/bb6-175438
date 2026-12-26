From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e136_foldv lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_tail lin3e566_core lin3e608_fold lin3e727_object lin3e729_caller lin3e729_slots lin3e731_render lin3e731_turn lin3e734_pair lin3e734_prices lin3e734_scale lin3e734_slots lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e42_fast lin3e96_ind lin3e608_fold.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e136_foldv lin3e731_render.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e565_tail lin3e566_core lin3e729_caller lin3e731_turn lin3e734_scale lin3e734_pair lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
From L3 Require Import lin3e734_prices lin3e729_slots lin3e734_slots lin3e727_object lin3e136_foldv.
Local Open Scope nat_scope.
Local Opaque Aword Bword.
Lemma slots_den d r u T :
 den (oldSlots d r u T) 0inf=itemsV (slotItems d r u []) (den T 0inf).
Proof.
 unfold oldSlots,slotRuns,slotItems.
 destruct (returnFields d r u) as [[[j g] [a|]] [b|]];
   cbn [trailRuns den];rewrite ?Aword_exact;try rewrite Bword_exact;try reflexivity.
 unfold runsA. rewrite Bword_exact. reflexivity.
Qed.
Theorem sweep_return n d r u b q T c :
 let P:=dP d in let h:=localDate (thirdLength u) in
 9<=u -> u mod 4=0 -> (2<=dlam d)%Z -> RegA P -> P mod 4=0 -> paidWindow d r h ->
 upRoom b P q -> scanning n b false P q (oldSlots d r u T) c ->
 exists dst,c -[tm]->* dst /\ scanning n (b+1) true (Pnx P) (overSlots P q) T dst.
Proof.
 intros P h L D Y R M Pay Room (s & W & G & t & H & A & ->).
 destruct (count_return d r u b q s L D Y R M Pay Room H) as (a & F & V).
 destruct (sweep_lawCV _ _ _ (V []) W G A (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & Rep0 & Path & _).
 unfold counted. rewrite slots_den.
 eexists. split;[exact Path|]. exists a,W1,G1,t1. exact (conj F (conj Rep0 eq_refl)).
Qed.
