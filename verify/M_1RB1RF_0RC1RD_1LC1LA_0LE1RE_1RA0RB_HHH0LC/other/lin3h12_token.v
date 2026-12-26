From L3 Require lin3b1_jump lin3e107_cfold lin3e17_val lin3e190_merge lin3e200_size lin3e20_zone lin3e212_upper lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e227_relay lin3e229_hit lin3e230_cost lin3e233_mark lin3e233_middle lin3e233_pass lin3e233_train lin3e240_guard lin3e242_fall lin3e242_limit lin3e257_gate lin3e258_forecast lin3e276_enter lin3e279_rows lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e34_tr lin3e38_lvk lin3e41_tow lin3e42_fast lin3e529_amount lin3e537_drive lin3e539_unwind lin3e582_path lin3e620_mass lin3e93_sweep lin3h07_young lin3h08_path lin3h09_down lin3h09_side lin3h10_token lin3h11_token lin3r20_round lin3t_round.
From L3 Require Import lin3e42_fast lin3e229_hit lin3r20_round lin3e107_cfold lin3e190_merge lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_gate.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3e34_tr lin3e258_forecast lin3e276_enter lin3e230_cost.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e582_path lin3e227_relay lin3e20_zone lin3e279_rows lin3t_round lin3h07_young lin3h08_path lin3e242_limit lin3e242_fall lin3e240_guard lin3e537_drive lin3e299_loose lin3e306_contact lin3e539_unwind lin3e216_room lin3e213_train lin3e529_amount lin3e233_pass lin3e233_train lin3e233_mark lin3e233_middle lin3h09_down lin3h09_side.
Import ListNotations.
From L3 Require Import lin3e200_size lin3e212_upper lin3e620_mass lin3e38_lvk lin3h10_token lin3h11_token lin3e93_sweep.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma last_len q p b : scales3 q p ->
 (Z.of_nat (olen1 (lastObj p b))<=Z.of_nat b+64*p4 q)%Z.
Proof.
 intros (A & J).
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq in C.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold lastObj. cbn [olen1]. rewrite Nat2N.id.
 lia.
Qed.
Theorem token_upper q p I B :
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat B<=8192*p4 q)%Z ->
 (exitToken q p I B<=4*p4 (3+z3 q p))%Z.
Proof.
 intros H M U.
 pose proof (last_len q p (paidG p) H) as O. rewrite paidG_eq in O.
 pose proof (proj1 (proj2 (train3_range _ _ _ H M))) as T.
 assert (G:lin3e190_merge.bias [] (3+z3 q p) tE=(-4*Z.of_nat (3+z3 q p)-8)%Z).
 { unfold lin3e190_merge.bias,normal. cbn [lin3r20_round.baseF tlen tc length]. lia. }
 unfold exitToken. rewrite G.
 assert (F:p4 (3+z3 q p)=(64*p4 (z3 q p))%Z).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p))%Z. rewrite !fourS. lia. }
 destruct H as (A & D).
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as C.
 rewrite !fourS in C. pose proof (four_pos q). rewrite Nat2Z.inj_add. lia.
Qed.
Lemma stop_cap P x g gf u m :
 let q:=S (Pnx P) in
 RegA P -> (4*x<=4^Z.of_nat P)%Z -> (0<=hitValue P x (Z.of_N g))%Z ->
 measured_child P x g u m -> (thirdGap P gf<=p4 q)%Z ->
 (Z.of_nat (stopMass P x g gf)<=4096*p4 q)%Z.
Proof.
 intros q R X H T B.
 destruct (stop_numbers P x g gf u m T) as [_ E]. rewrite <-E.
 apply (mass_upper P x g u m _ R X H T). fold q. pose proof (four_pos q). lia.
Qed.
Fixpoint capT (ds:list ldat) (ss:list lst) r {struct ds} : Prop :=
 match ds,ss with
 | d::t,(rs,G,Some g,Some gf)::z =>
    match t with
    | [] => let P:=dP d in let x:=outR d r (length rs) in
        RegA P /\ (4*x<=4^Z.of_nat P)%Z /\ (0<=hitValue P x (Z.of_N g))%Z /\
        (thirdGap P gf<=p4 (S (Pnx P)))%Z
    | _::_ => capT t z (forecast d r (length rs,G,Some g,Some gf))
    end
 | _,_ => False
 end.
Local Opaque lin3e246_phase.stoppedOdd lin3e276_trail.left_labels measured_child.
Lemma fallen_cap ds : forall ss r s n l p b v dst,
 scales3 (child_size ds) p -> capT ds ss r -> fallenT ds ss r s n l p b v dst ->
 (tokT ds ss r p<=4*p4 (3+z3 (child_size ds) p))%Z.
Proof.
 induction ds as [|d t IH];intros ss r s n l p b v dst H Cap T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try contradiction.
 destruct T as (Bs & a & m & X & Y & Z0 & T).
 destruct t as [|e t].
 - destruct T as (-> & Mid & _). destruct Cap as (R & Xb & Hit & Gap).
   unfold tokT. cbn [valT massT child_size] in *.
   apply (token_upper _ _ _ _ H Mid).
   pose proof (stop_cap _ _ _ _ _ _ R Xb Hit Z0 Gap) as U. cbv zeta in U.
   pose proof (four_pos (S (Pnx (dP d)))). lia.
 - exact (IH u _ _ _ _ p b v dst H Cap T).
Qed.
Theorem exit_cap n Fb Q d ds row t c p b r :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let f:=3+z3 (child_size (d::ds)) p in
 dP d=upperP ka -> scales3 (child_size (d::ds)) p ->
 paidG p<=b -> (16*p4 f<=Z.of_nat b)%Z ->
 shortPath d ds row t rr -> capT (d::ds) (row::t) rr ->
 irrFar n Fb true (S (S p)) b r Q (zoneT (d::ds) (row::t) []) c ->
 (2<=tokT (d::ds) (row::t) rr p<=4*p4 f)%Z.
Proof.
 intros ka rr f E Size Paid High H Cap (F & R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (rows_overT _ _ _ _ _ _ R p b r mid Size Paid High Far Stop) as (mid2 & Run & Fall).
 split;[|exact (fallen_cap _ _ _ _ _ _ _ _ _ _ Size Cap Fall)].
 destruct (restoreT _ _ _ _ _ _ _ _ _ _ Size Fall) as (Bs & Low & _). revert Low. unfold rr,ka. generalize (tokT (d :: ds) (row :: t) (balanceAt (level n) (17 + 8 * Q) (2 + 2 * Q)) p). clear. intros z Low. lia.
Qed.
Theorem drive_info n Fb R Q ds ss C x v c :
 let ka:=level n in
 drives (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 freeAtT n Fb R Q (zoneT ds ss [loose C v]) c -> contact_info C x v.
Proof.
 intros ka D0 Free.
 destruct (open_upT _ _ _ _ _ _ Free) as (s & m & Y0 & Data & A1 & B1 & ->).
 destruct (D0 s m Y0 A1 B1 (freeLeftT n Fb Q) R) as (mid & Move & H).
 exact (proj1 (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.
Theorem frozen_cap n Fb death s g tail Q ds ss C x v c p :
 let ka:=level n in let q:=PEof C in
 let D:=lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v) in
 let B:=contact_mass C x (lin3e306_descend.left_gap C v) in
 RegA C -> (0<=x)%Z -> (4*x<=4^Z.of_nat C)%Z -> scales4 q p ->
 drives (upperP ka) ds ss (balanceAt ka (17+8*Q) (2+2*Q)) C x v ->
 irrFar n Fb death s g tail Q (zoneT ds ss [loose C v]) c ->
 (credit4 q p D B<=11*p4 (finalSize q p))%Z.
Proof.
 intros ka q D B Reg X0 X1 Sc Dr (_ & R & _ & Free).
 exact (frozen_upper C p x v Reg X0 X1 Sc (drive_info n Fb R Q ds ss C x v c Dr Free)).
Qed.
