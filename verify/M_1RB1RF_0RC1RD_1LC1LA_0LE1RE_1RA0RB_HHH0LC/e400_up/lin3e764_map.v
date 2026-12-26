From L3 Require lin3e27_geo lin3e302_pure lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e42_fast lin3e555_order lin3e566_weight lin3e584_row lin3e630_seed lin3e634_seed lin3e641_shift lin3e653_find lin3e653_site lin3e682_model lin3e764_clock.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_fin lin3e42_fast lin3e302_pure lin3e555_order lin3e566_weight lin3e653_find lin3e584_row lin3e634_seed lin3e641_shift lin3e630_seed.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site lin3e682_model.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify muL lamT kapT lin3e530_ledger.passAt factor gainAt.
Definition pointZ z k i r u :=
 (i,u,boundary_at (fits k i r u) (u/2),stampZ z i u).
Definition phaseZ z i := if i =? 4+z then 3 else 5.
Definition liftZ z k i r :=
 let l:=lamT i in let h:=phaseZ z i in
 ((factor (PL k (S i)) l*(gainAt l (h-1) (h/2-1)*vL l (kapT k i) r)-kapT k (S i))/(lamT (S i)-1))%Z.
Fixpoint chooseZ z k b i r m last {struct b} :=
 match b with 0=>last | S a=>
 let u:=dueAge k i r m in let s:=if u <? m then pointZ z k i r u else last in
 chooseZ z k a (S i) (liftZ z k i r) ((u-phaseZ z i-4)/4) s end.
Definition cutoffZ k z :=
 let r:=firstCash k in let x:=dueAge k 1 r (allowance1 k) in
 chooseZ z k (2+(k-7)) 2 (liftZ z k 1 r) ((x-9)/4) (pointZ z k 1 r x).
Definition readingZ z s := (tier s,age s,marker s,dateZ z s).
Lemma point_row z k i r u :
 pointZ z k (3+i) r u=readingZ z (Site (3+i) (profile k i) r u).
Proof. reflexivity. Qed.
Lemma phase_row z i : phaseZ z (3+i)=strideZ z i.
Proof.
 unfold phaseZ,strideZ. destruct (Nat.eqb_spec (3+i) (4+z)), (Nat.eqb_spec i (S z));lia.
Qed.
Local Transparent gainAt.
Lemma plain_lift z k i r : i<>4+z ->
 liftZ z k i r=childStart (PL k (S i)) (lamT i) (kapT k i) r.
Proof.
 intro H. unfold liftZ,phaseZ. rewrite (proj2 (Nat.eqb_neq i (4+z)) H).
 cbv zeta. unfold gainAt.
 change (Z.of_nat (5/2-1)) with 1%Z.
 change (Z.of_nat (5-1-(5/2-1))) with 3%Z.
 rewrite Z.pow_1_r. unfold childStart,childWeight. rewrite kapT_S.
 rewrite <- (Z.mul_assoc (muL _) (_^3) (vL _ _ _)). reflexivity.
Qed.
Lemma paid_lift start k z r h :
 let d:=profile k z in
 7<=k -> h=strideZ start z -> fourFund d r h -> fourFund d r (h+4) ->
 liftZ start k (3+z) r=next_input d r h.
Proof.
 intros d K H F G.
 assert (B:h=3 \/ h=5) by (rewrite H;unfold strideZ;destruct (z =? S start);auto).
 pose proof (delivered_mass d r (profile k (S z)) h
   (regA_PL k (S (S (rowIndex z))) ltac:(lia)) (profile_next k z)
   ltac:(lia) ltac:(destruct B as [->| ->];reflexivity) F G) as E.
 unfold liftZ. rewrite phase_row,<-H. cbv zeta.
 change (vL (lamT (S (3+z))) (kapT k (S (3+z))) (next_input d r h)=
   factor (PL k (S (3+z))) (lamT (3+z)) *
    (gainAt (lamT (3+z)) (h-1) (h/2-1)*vL (lamT (3+z)) (kapT k (3+z)) r))%Z in E.
 rewrite <-E. unfold vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by (pose proof (lamT_ge (S (3+z)));lia).
 reflexivity.
Qed.
