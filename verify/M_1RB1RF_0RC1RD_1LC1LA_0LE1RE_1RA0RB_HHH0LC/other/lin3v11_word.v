From BusyCoq Require Individual62 TM.
From L3 Require lin3e107_cfold lin3e111_conv lin3e111_marg lin3e123_tg lin3e206_toll lin3e472_entry lin3e472_return lin3e476_step lin3e599_paid lin3e606_gate lin3e606_map lin3e608_fold lin3e608_map lin3e608_transfer lin3e618_gap lin3e681_map lin3e684_advance lin3e707_cost lin3e714_reserve lin3e714_train lin3e721_fund lin3e740_test lin3e741_even lin3e91_chain lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e96_ind lin3e107_cfold lin3e111_marg lin3e123_tg lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e476_step lin3e606_gate lin3e606_map lin3e472_entry lin3e472_return lin3e123_tg lin3e206_toll lin3e96_ind lin3e107_cfold lin3e91_chain lin3e608_map lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e608_transfer lin3e618_gap lin3e741_even lin3e681_map lin3e684_advance lin3e721_fund lin3e111_marg lin3e714_reserve lin3e714_train lin3e740_test lin3e599_paid lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 credit.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque restored LevelInv.
From L3 Require Import lin3e740_test lin3e684_advance lin3e721_fund lin3e93_sweep.
Local Open Scope nat_scope.
Lemma freeze_budgetG r m q I P b :
 (1<=r<=1073741824)%Z -> 128<=P -> 64<=q -> q<=limit P -> paidEnd m q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) ->
 (12*Z.of_nat q+12<=I /\ credit m+3*p4 (q-17)<=I-4*Z.of_nat q-6)%Z.
Proof.
 intros Rr L Q U D A.
 destruct (bounds r (p4 P) K1 0 q b _ ltac:(lia) (big_price P L) (lin3e707_cost.small_cost P q L U) A)
    as (t & M & B & C).
 cbn [Mg] in M. cbn [zl keep isV] in C. pose proof (BQ_ge q).
 assert (Y:(256*p4 (q-16)<=p4 q)%Z).
 { replace 256%Z with (4^4)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (Y2:(65536*p4 (q-16)<=p4 q)%Z).
 { replace 65536%Z with (4^8)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 pose proof (big_price P L). unfold paidEnd in D. rewrite (spare q Q) in Y,Y2,D.
 pose proof (p4_pos (q-17)).
 assert (Y3:(p4 q=17179869184*p4 (q-17))%Z).
 { replace 17179869184%Z with (4^17)%Z by reflexivity.
   rewrite !p4_eq,<-Z.pow_add_r by lia. f_equal. lia. }
 assert (Y4:(4*Z.of_nat (q-17)+5<=p4 (q-17))%Z).
 { rewrite p4_eq. replace (q-17) with (3+(q-20)) by lia. generalize (q-20). intro k.
   induction k as [|k IH];[cbn;lia|].
   replace (Z.of_nat (3+S k)) with (Z.succ (Z.of_nat (3+k))) by lia. rewrite Z.pow_succ_r by lia. lia. }
 assert (C2:forall z y:Z,(z<=r*y -> 0<z -> z<=1073741824*y)%Z) by (intros z y Z1 Z2;nia).
 pose proof (p4_pos q).
 first [pose proof (C2 _ _ C ltac:(lia));lia|lia].
Qed.
Theorem frozen_stepG r m q I W G a P b :
 let src:=counted m (K1,[],q,I) W G a (fun x=>x) in let T:=a+cl K1 [] W+N.to_nat G in
 (1<=r<=1073741824)%Z ->
 3<=m -> 128<=P -> q<=limit P -> paidEnd m q -> funded m true q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) -> Rep (K1,[],q,I) W G -> c0 -[tm]->+ src ->
 exists dst,src -[tm]->+ dst /\ afterSweep m true q T I dst.
Proof.
 intros src T Rr M L U D [Long Height] A R B.
 pose proof Long as (F & Q & N & _).
 destruct (freeze_budgetG r m q I P b Rr L Q U D A) as (X & Low).
 destruct (freeze_return m q I W G a Q X R) as (pay & E & Run).
 fold T in E.
 destruct (frozen_both m pay q (3*p4 (q-17)) ltac:(pose proof (p4_pos (q-17));lia) ltac:(lia))
    as (gd & Path & Eq & Room).
 pose proof (progress_trans _ _ _ _ Run Path) as Step.
 pose proof (frozen_residue m q (Z.of_nat T+I) pay gd E Eq) as Digit.
 rewrite mark_digit,finite_charge in Digit.
 assert (V:LevelInv m true q gd (outDigit true T I)
   (DthAt (S m) (Fb1R (S m)) false gd (right_at true q))).
 { exact (conj M (conj (progress_trans _ _ _ _ B Step) (conj F (conj Room
      (conj eq_refl (conj N Digit)))))). }
 pose proof (restore_request _ _ _ (fields_full _ _ _ _ _ _ V) Height) as Restore.
 eexists. split;[exact Step|].
 assert (J:Z.of_nat gd=entryGap m true q T I).
 { unfold entryGap,foldChange. lia. }
 assert (K:outGap m true q T I=gd).
 { unfold outGap. rewrite <-J. apply Nat2Z.id. }
 unfold afterSweep. rewrite K. exact (conj J (conj V (conj Long Restore))).
Qed.
