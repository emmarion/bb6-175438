From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e190_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e240_count lin3e136_gap lin3e213_train lin3e213_contact lin3e216_room lin3e240_train lin3e214_end lin3e240_finish lin3e77_real lin3m2_ahalf lin3e240_pass lin3e240_size lin3e136_d1 lin3e197_span lin3e242_limit lin3e82_tok lin3e93_sweep lin3e249_guard lin3e249_range lin3e249_train lin3e242_fall lin3e44_reach.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma behind5 q p I g : scales5 q p -> within5 q I ->
 StepOKC (awake q p I) (fbehind p g) (length (fbL p g)) (out4 q p g I).
Proof.
 intros H M.
 destruct (wake5_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train5 q p _ (proj1 H) (proj2 H) Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train5_bounds _ _ _ H M) as (B & A & _).
 assert (V:vend (phase4 (p+q) (trainValue4 q p I)) false (N.of_nat g)=Some (out4 q p g I)).
 { unfold vend,phase4. cbv zeta. rewrite B.
   assert (L:0<=lval [0%nat] (p+q) (trainValue4 q p I)).
   { unfold lval. change (hv [0%nat]) with 0. pose proof (four_pos (p+q)). lia. }
   rewrite (proj2 (Z.leb_le _ _) L). unfold out4. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia. reflexivity. }
 pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
Local Open Scope nat_scope.
Theorem frozen_sweep5 q p I g :
 scales5 q p -> within5 q I -> Nfz p<=g ->
 StepOKC (waking q I) (fun r=>WOv (S p) *> [S0]^^g *> r)
    (length (fzBL p g)) (out4 q p (g-Nfz p) I).
Proof.
 intros H M D W G R l n r.
 destruct (wake5_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (counted_wake q p I (g-Nfz p) P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 replace (Nfz p+(g-Nfz p)) with g in F,L by lia.
 destruct (behind5 q p I (g-Nfz p) H M X T J l u r) as (Y & V & m & U & K & Z0).
 exists Y,V,m. split;[exact U|]. split;[|lia].
 rewrite WOv_fzB by exact P. exact (evstep_trans _ _ _ _ F K).
Qed.
Theorem passB5 q p D B g l r :
 scales5 q p -> Nfz p<=g -> within5 q (value q D) ->
 ready q D B ->
 exists dst, point q D B l (WOv (S p) *> [S0]^^g *> r) -[tm]->* dst /\
 left4 q p D B g l r dst.
Proof.
 intros H G M (J & Z0 & C).
 assert (Q:10<=q) by (destruct H as [[? ?] ?];lia).
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozen_sweep5 q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
Local Open Scope Z_scope.
Lemma ending_bounds5 q p I : scales5 q p -> within5 q I ->
 let e:=finalSize q p in
 12*Z.of_nat e<=ending4 q p I /\ ending4 q p I<=5*p4 e.
Proof.
 intros S5 M e. pose proof (proj1 S5) as S0a.
 destruct (train5_bounds q p I S5 M) as (_ & L & U).
 pose proof (scale_square (p+q) ltac:(destruct S0a;lia)).
 assert (E:p4 e=16*p4 (p+q)).
 { change (p4 (S (S (p+q)))=16*p4 (p+q)). rewrite !fourS. lia. }
 assert (T:Z.of_nat e=Z.of_nat (p+q)+2) by (unfold e,finalSize;lia).
 unfold ending4. nia.
Qed.
Lemma far5 q p I g :
 let e:=finalSize q p in let V:=ending4 q p I-Z.of_nat (g-Nfz p) in
 scales5 q p -> within5 q I -> 32*p4 e<=Z.of_nat g ->
 (Nfz p<=g /\ 12*e<=g-Nfz p)%nat /\ 16*p4 e<=gdead e V.
Proof.
 intros e V H5 M G. pose proof (proj1 H5) as H.
 pose proof (proj2 (ending_bounds5 _ _ _ H5 M)) as U. fold e in U.
 pose proof (rear_cost p (proj1 H)) as K.
 pose proof (compare_p4 (S (S p)) e ltac:(unfold e,finalSize;lia)) as B. rewrite !fourS in B.
 pose proof (p4_lin e ltac:(unfold e,finalSize;destruct H;lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp (e-1)) as P. replace (S (e-1)) with e in P by (unfold e,finalSize;lia).
 assert (Q:(5<=e)%nat) by (unfold e,finalSize;destruct H;lia).
 unfold gdead,V. rewrite fourS. lia.
Qed.
Local Open Scope nat_scope.
Lemma finish5 q p D B g l tail c :
 let e:=finalSize q p in let I:=value q D in
 scales5 q p -> within5 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 left4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e I H5 M G (W & V & m & R & A & ->). pose proof (proj1 H5) as H.
 destruct (far5 _ _ _ _ H5 M G) as ((_ & Gap) & Paid).
 pose proof (proj1 (ending_bounds5 _ _ _ H5 M)) as F.
 fold e in Gap,Paid,F.
 set (x:=N.to_nat V+(g-Nfz p)).
 set (J:=(ending4 q p I-Z.of_nat (g-Nfz p))%Z).
 assert (Q:5<=e) by (unfold e,finalSize;destruct H;lia).
 assert (T:Rep (K1,[0],e,J) W (N.of_nat x)).
 { destruct R as (X & L & B0 & U).
   split;[exact X|]. split;[exact L|]. split;[reflexivity|].
   change (Eh [0%nat] W=(16*trainValue4 q p I+16-Z.of_nat (Nfz p-Nfz p)+Z.of_N V)%Z) in U.
   unfold J,x,ending4. lia. }
 pose proof (p4_lin e Q) as P. rewrite <-p4_eq in P.
 fold J in Paid.
 destruct (death_1 0 e J W (N.of_nat x) ltac:(lia) T
   ltac:(unfold J,x;lia) ltac:(unfold x;lia) ltac:(lia) l m tail) as (y & Run & Y).
 exists y,(Z.to_nat (gdead e J)).
 split.
 - change (m+cl K1 [0] W+N.to_nat V=B+length (fzBL p (Nfz p))) in A.
   unfold credit4. fold e I. unfold J,x in Y. rewrite fourS in Y |- *. lia.
 - split.
   + unfold rest4. fold e I J. lia.
   + rewrite Nat2N.id in Run. unfold x in Run. rewrite zsplit in Run.
     replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
Theorem throughB5 q p D B g l tail :
 let e:=finalSize q p in
 scales5 q p -> within5 q (value q D) -> ready q D B -> (32*p4 e<=Z.of_nat g)%Z ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 point q D B l (WOv (S p) *> [S0]^^g *> tail) -[tm]->+ exit4 e l y b tail.
Proof.
 intros e H M R G.
 pose proof (proj1 (proj1 (far5 _ _ _ g H M G))) as E.
 destruct (passB5 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) H (le_n _) M R) as (c & A & Y).
 rewrite <-zsplit in A. replace (Nfz p+(g-Nfz p)) with g in A by lia.
 destruct (finish5 q p D B g l tail c H M G Y) as (y & b & Ly & U & Walk).
 exists y,b. split;[exact Ly|]. split;[exact U|]. exact (evstep_progress_trans _ _ _ _ A Walk).
Qed.
Theorem overflowB q p D B l :
 let e:=finalSize q p in
 scales5 q p -> within5 q (value q D) -> ready q D B ->
 exists y, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 forall b, point q D B l (WOv (S p) *> 0inf) -[tm]->+ exit4 e l y b 0inf.
Proof.
 intros e H M R.
 destruct (throughB5 q p D B (Z.to_nat (32*p4 e)) l 0inf H M R) as (y & b0 & Ly & _ & Run).
 { clear. unfold e. pose proof (four_pos (finalSize q p)). lia. }
 exists y. split;[exact Ly|]. intro b.
 rewrite lin3e44_reach.zeros_blank in Run.
 unfold exit4,lin3e197_span.behind in *. rewrite lin3e44_reach.zeros_blank in Run.
 rewrite lin3e44_reach.zeros_blank. exact Run.
Qed.
