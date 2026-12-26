From L3 Require lin3e27_geo lin3e302_pure lin3e39_inst lin3e41_tow lin3e523_paid lin3e524_update lin3e530_ledger lin3e549_error lin3e549_field lin3e549_weight lin3e566_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e302_pure lin3e549_weight lin3e549_error lin3e549_field.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e288_reserve.save lin3e271_full.train_cost.
From L3 Require Import lin3e566_stream.
Local Open Scope Z_scope.
Definition childWeight P l V := factor P l*(muL l*(l^3*V)).
Definition childStart P l k r :=
 (childWeight P l (vL l k r)-kapLv l k P)/(lamNext l-1).
Definition childTerm P l k r h :=
 inputAt (lamNext l) (kapLv l k P) (childStart P l k r) h.
Lemma start_mass d r : rowReady d r 0 ->
 upMass d (rowSend d r 0)=childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (row_mass _ _ _ H).
 pose proof (proj1 (proj2 (proj1 H))) as L.
 unfold childWeight,projected,rowCore,cycleCore,passAt,inputAt.
 rewrite exit_mass,scaled_mass by lia.
 change (Z.of_nat (1+2*0)) with 1.
 change (Z.of_nat (4+4*0-(1+2*0))) with 3. ring.
Qed.
Lemma start_payment d r : rowReady d r 0 ->
 rowSend d r 0=childStart (dP d) (dlam d) (dkap d) r.
Proof.
 intro H. pose proof (lamNext_ge _ (proj1 (proj2 (proj1 H)))) as M.
 unfold childStart. rewrite <-(start_mass _ _ H).
 unfold upMass,vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
Theorem stream_law d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 rowSend d r h=childTerm (dP d) (dlam d) (dkap d) r h.
Proof.
 induction h as [|h IH];intro H.
 - exact (start_payment d r (H 0%nat (le_n _))).
 - rewrite row_step by (apply H;lia). rewrite IH by (intros;apply H;lia).
   reflexivity.
Qed.
Theorem stream_mass d r h :
 (forall i,(i<=h)%nat -> rowReady d r i) ->
 upMass d (rowSend d r h)=lamNext (dlam d)^Z.of_nat h*
  childWeight (dP d) (dlam d) (vL (dlam d) (dkap d) r).
Proof.
 intro H. rewrite (stream_law d r h H).
 unfold childTerm,inputAt,upMass. rewrite scaled_mass.
 rewrite <-(start_payment d r (H 0%nat ltac:(lia))).
 rewrite <-(start_mass _ _ (H 0%nat ltac:(lia))). reflexivity.
Qed.
