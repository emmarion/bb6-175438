From BusyCoq Require Individual62 TM.
From L3 Require lin3e107_cfold lin3e111_conv lin3e472_return lin3e476_step lin3e599_paid lin3e606_gate lin3e606_map lin3e608_fold lin3e608_map lin3e608_transfer lin3e618_gap lin3e681_map lin3e684_advance lin3e714_reserve lin3e714_train lin3e721_fund lin3e740_test lin3e741_cost lin3e741_even lin3e91_chain lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e476_step lin3e606_gate lin3e606_map lin3e472_return lin3e96_ind lin3e107_cfold lin3e91_chain lin3e608_map lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e608_transfer lin3e618_gap lin3e741_even lin3e681_map lin3e684_advance lin3e721_fund lin3e714_reserve lin3e714_train lin3e740_test lin3e599_paid lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e206_toll.credit.
From L3 Require Import lin3e741_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque restored LevelInv.
Theorem frozen_step m q I W G a P b :
 let src:=counted m (K1,[],q,I) W G a (fun x=>x) in let T:=a+cl K1 [] W+N.to_nat G in
 3<=m -> 128<=P -> q<=limit P -> paidEnd m q -> funded m true q ->
 margin 16 (p4 P) K1 0 q b (K1,[],q,I) -> Rep (K1,[],q,I) W G -> c0 -[tm]->+ src ->
 exists dst,src -[tm]->+ dst /\ afterSweep m true q T I dst.
Proof.
 intros src T M L U D [Long Height] A R B.
 pose proof Long as (F & Q & N & _).
 destruct (freeze_budget m q I P b L Q U D A) as (X & Low).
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
