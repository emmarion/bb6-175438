(* lin3xs6_z_v11_word: lin3v11_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_word. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3e107_cfold lin3e111_conv lin3e111_marg lin3e123_tg lin3e206_toll lin3e472_entry lin3e472_return lin3e476_step lin3e599_paid lin3e606_gate lin3e606_map lin3e608_fold lin3e608_map lin3e608_transfer lin3e618_gap lin3e681_map lin3e684_advance lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e721_fund lin3e740_test lin3e741_even lin3e91_chain lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e96_ind lin3e107_cfold lin3e111_marg lin3e123_tg lin3e608_fold lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e476_step lin3e606_gate lin3e606_map lin3e472_entry lin3e472_return lin3e123_tg lin3e206_toll lin3e96_ind lin3e107_cfold lin3e91_chain lin3e608_map lin3e111_conv.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e608_transfer lin3e618_gap lin3e741_even lin3e681_map lin3e684_advance lin3e721_fund lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e740_test lin3e599_paid lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e740_test lin3e684_advance lin3e721_fund lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v11_word.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 credit.
Local Open Scope nat_scope.
Local Opaque restored LevelInv.
Local Open Scope nat_scope.
Lemma freeze_budgetG r m q I P b :
 (1<=r<=r)%Z -> 128<=P -> 64<=q -> q<=limit P -> paidEnd m q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) ->
 (12*Z.of_nat q+12<=I /\ credit m+3*p4 (q-17)<=I-4*Z.of_nat q-6)%Z.
Proof. intros (R & _) L Q U D F. exact (lin3v11_word.freeze_budgetG 1073741824 m q I P b ltac:(lia) L Q U D (lin3xs6_rel.marginF_cap r (p4 P) K1 0 q b (K1,[],q,I) R F)). Qed.
Theorem frozen_stepG r m q I W G a P b :
 let src:=counted m (K1,[],q,I) W G a (fun x=>x) in let T:=a+cl K1 [] W+N.to_nat G in
 (1<=r<=r)%Z ->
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
