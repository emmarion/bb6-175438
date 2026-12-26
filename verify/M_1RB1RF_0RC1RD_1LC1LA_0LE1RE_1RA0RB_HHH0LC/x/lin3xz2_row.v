(* lin3xz2_row, by hand (stage lin3xz2): ONE MORE VISIT OF A TIED ROW THAT PAYS.  The row is an argument (level k, index j >= 2); no ledger of a level kind.
     Hypotheses of the section: rU k j = rM k j (tied), tollL <= its price there (lin3xz2_num.tie_pays gives it above any row that ends before its deadline at a date 0 mod 4).
   tie_ready : the row is ready for the added date;   tie_visit : walks at the deadline's own input, the runs with deadline m -> the runs with deadline S m.
   TieReads  : THE READING this stage does not prove (owner lin3xz1): the raised row (date m, deadline S m) read from the entry front FE, marker 0 saved or gone at m.  No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy4_raise lin3xw3_top lin3e729_ready lin3e648_initial lin3e763_facts lin3e771_retry lin3e647_price lin3e729_row lin3xu0_row lin3ya6_lcover lin3f27_fold.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e672_lean lin3xu0_state lin3xv4_state lin3xv6_kind lin3ya6_lcover.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation limitAt := lin3e653_find.limitAt.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Definition TieReads : Prop := forall k j, 7<=k -> j+4<=k -> 2<=j -> rU k j=rM k j -> 13<=rU k j ->
 (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z -> raisedOK k j -> RW k j true lin3f27_link.FE.
Section Tie.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis J2 : 2<=j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Hypothesis Te : u=m.
Hypothesis Tl : (tollL P<=rowPrice d r m)%Z.
Lemma tie_over : (dM d<rowPrice d r m)%Z.
Proof. destruct (lin3xu0_row.row_rapid k j K J) as (_ & _ & _ & A & B & _). lia. Qed.
Lemma tie_date : limitAt d r (S m)=u.
Proof.
 destruct (lin3xu0_row.date_stop k j K) as (_ & _ & Old). rewrite Te in Old.
 pose proof (lin3xw3_top.limit_most d r (S m) m tie_over) as A. pose proof (lin3xw3_top.limit_ge d r (S m) m ltac:(lia) Old) as B. lia.
Qed.
Lemma ready_at m1 : lin3e729_row.readyRow d r (S j) (limitAt d r m1) m1.
Proof.
 clear Te Tl. destruct j as [|[|z]];[lia|lia|]. destruct z as [|i].
 - exact (lin3e729_ready.ready_higher k 0 _ (S (k-7)) _ m1 K ltac:(lia) (lin3e648_initial.fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl)).
 - exact (lin3e729_ready.ready_higher k (S i) _ (k-S i-6) _ m1 K ltac:(lia) (lin3e763_facts.generated_facts k (S i) (k-S i-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))).
Qed.
Theorem tie_ready : lin3e729_row.readyRow d r (S j) u (S m).
Proof. pose proof (ready_at (S m)) as R. rewrite tie_date in R. exact R. Qed.
Theorem tie_visit T : walks P (rowIn d r m) [] (rowsRuns [rowV k j false Tie] T) [] (rowsRuns [rowV k j true Tie] T).
Proof.
 pose proof (lin3xu0_row.row_rapid k j K J) as Rap.
 assert (Pu:(tollL P<=rowPrice d r u)%Z) by (rewrite Te;exact Tl).
 change (rowV k j false Tie) with (rowV k j false Paid). change (rowV k j true Tie) with (rowV k j true Paid).
 rewrite !(lin3xy4_raise.paid_runs k j _ T Pu). unfold lim.
 exact (lin3e771_retry.retry_more d r (S j) u m T (lin3e771_retry.extend_stop d r m u Rap (lin3xu0_row.date_stop k j K) Tl) tie_ready ltac:(lia) Tl).
Qed.
End Tie.
