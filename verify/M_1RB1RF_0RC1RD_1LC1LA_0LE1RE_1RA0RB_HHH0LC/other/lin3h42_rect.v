From L3 Require lin3e229_hit lin3e257_div lin3e257_exit lin3e257_gate lin3e271_full lin3e288_class lin3e288_reserve lin3e34_tr lin3e41_tow lin3e42_fast lin3e525_tick lin3e526_scan lin3e581_paid lin3e93_sweep lin3h22_general lin3h24_nine lin3h24_two lin3h30_ladder lin3h31_full lin3h32_line lin3h40_route lin3h40_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e526_scan lin3e288_class lin3e288_reserve lin3h24_nine lin3h30_ladder lin3e257_exit lin3e271_full lin3e34_tr lin3e525_tick lin3h22_general lin3h24_two lin3e257_div lin3e42_fast lin3h31_full lin3h32_line lin3e229_hit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h40_route lin3e581_paid lin3h40_row.
Local Open Scope Z_scope.
Definition rowRect (e:ldat) (W:Z) (x:nat -> Z) (U K:nat) : Prop :=
 LvD e /\ RegA (dP e) /\ (4<=dP e)%nat /\ 4<=dlam e /\ 0<=W /\
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) /\
 (forall u k v, (k<=u)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) /\
 (forall u1 k1 u2 k2 b c d, massG e W (cfL (dlam e) u1 k1) b -> massG e W (cfL (dlam e) u2 k2) c ->
   0<=hitY (dP e) b c d -> accepts (dP e) (hitY (dP e) b c d)).
Theorem rect_of e W x U0 U K : rowRoute e W x U0 ->
 (forall u, (u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v, (k<=u)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v) ->
 rowRect e W x U K.
Proof.
 intros (HD & HR & H4 & Hl & HW & _ & _ & Hcert) Hin Htest.
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 split;[exact Hin|]. split;[exact Htest|exact Hcert].
Qed.
Lemma ladder_okR e W U K (Htest:forall u k v, (k<=u)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> okG e v)
 u rs : forall k, ladderG e W u k rs -> (k+length rs<=S u)%nat -> (u<=U)%nat -> (k+length rs<=S K)%nat -> Forall (okG e) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2 H3;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) H2 ltac:(lia))].
 exact (Htest u k a ltac:(lia) H2 ltac:(lia) A).
Qed.
Theorem rect_place e W x U K u rs G bf t : rowRect e W x U K ->
 let P:=dP e in let x1:=x (S u) in
 ladderG e W u 0 rs -> (length rs<=S u)%nat -> (S u<=U)%nat -> (length rs<=K)%nat ->
 readyGap e (rs,G,None,bf) ->
 Rise P x1 (lvOf P (rs,G,None,bf)::t) (lvOf P (newL P x1 rs,sixGap P,Some (hold P G (lastPaid P x1 rs)),bf)::t) /\
 readyGap e (newL P x1 rs,sixGap P,Some (hold P G (lastPaid P x1 rs)),bf) /\
 ladderG e W (S u) 0 (newL P x1 rs) /\ length (newL P x1 rs)=S (length rs) /\
 massG e W (cfL (dlam e) (S u) (length rs)) (lastPaid P x1 rs) /\ okG e (lastPaid P x1 rs).
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x1 L Hn HU HK G0.
 assert (A1:massG e W (dlam e^Z.of_nat (S u)) x1) by exact (Hin (S u) ltac:(lia)).
 assert (L1:ladderG e W (S u) 0 (newL P x1 rs)) by exact (ladder_newG e W H4 u P x1 rs Hn A1 L).
 assert (N1:length (newL P x1 rs)=S (length rs)) by apply newL_length.
 pose proof (ladder_okR e W U K Htest u rs 0 L ltac:(lia) ltac:(lia) ltac:(lia)) as F0.
 pose proof (ladder_okR e W U K Htest _ _ 0 L1 ltac:(lia) ltac:(lia) ltac:(lia)) as F1.
 pose proof (ok_budgetedG e HD H4 x1 rs F0 F1) as B1.
 destruct (place_state e x1 rs G bf t B1 G0) as (R1 & G1).
 split;[exact R1|]. split;[exact G1|]. split;[exact L1|]. split;[exact N1|].
 split;[exact (paid_massG e W H4 Hl u P x1 rs Hn A1 L)|].
 exact (proj1 (Forall_forall _ _) F1 _ (newL_last P x1 rs)).
Qed.
Theorem rect_merge e W x U K u rs g t : rowRect e W x U K ->
 let P:=dP e in let x1:=x (S u) in let b:=lastPaid P x1 rs in
 ladderG e W u 0 rs -> (length rs<=S u)%nat -> (S u<=U)%nat -> (length rs<=K)%nat ->
 readyGap e (rs,sixGap P,Some g,None) ->
 Rise P x1 (lvOf P (rs,sixGap P,Some g,None)::t) (lvOf P (removelast (newL P x1 rs),ownOf P b,None,Some (keep P g b))::t) /\
 readyGap e (removelast (newL P x1 rs),ownOf P b,None,Some (keep P g b)) /\
 ladderG e W (S u) 0 (removelast (newL P x1 rs)) /\ length (removelast (newL P x1 rs))=length rs /\
 massG e W (cfL (dlam e) (S u) (length rs)) b /\ okG e b.
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x1 b L Hn HU HK G0.
 assert (A1:massG e W (dlam e^Z.of_nat (S u)) x1) by exact (Hin (S u) ltac:(lia)).
 assert (L1:ladderG e W (S u) 0 (newL P x1 rs)) by exact (ladder_newG e W H4 u P x1 rs Hn A1 L).
 assert (N1:length (newL P x1 rs)=S (length rs)) by apply newL_length.
 pose proof (ladder_okR e W U K Htest u rs 0 L ltac:(lia) ltac:(lia) ltac:(lia)) as F0.
 pose proof (ladder_okR e W U K Htest _ _ 0 L1 ltac:(lia) ltac:(lia) ltac:(lia)) as F1.
 pose proof (ok_budgetedG e HD H4 x1 rs F0 F1) as B1.
 pose proof (proj1 (Forall_forall _ _) F1 _ (newL_last P x1 rs)) as Ok. fold b in Ok.
 destruct (merge_state e x1 rs g t B1 G0 (proj2 (proj2 Ok))) as (R1 & G1).
 split;[exact R1|]. split;[exact G1|]. split;[exact (ladder_cutG _ _ _ _ _ L1)|].
 split;[rewrite cut_length,N1;lia|].
 split;[exact (paid_massG e W H4 Hl u P x1 rs Hn A1 L)|exact Ok].
Qed.
Theorem rect_carry e W x U K u rs3 G a b c u1 k1 u2 k2 : rowRect e W x U K ->
 let P:=dP e in let x4:=x (S u) in
 let g:=train_cost P b c in let gf:=save P G a b in let d:=lastPaid P x4 rs3 in
 let rs4:=removelast (newL P x4 rs3) in let G4:=(Z.to_N (token P d g)-2)%N in
 ladderG e W u 0 rs3 -> (length rs3<=S u)%nat -> (S u<=U)%nat -> (length rs3<=K)%nat -> rich P G ->
 massG e W (cfL (dlam e) u1 k1) b -> massG e W (cfL (dlam e) u2 k2) c ->
 (k1<=u1)%nat -> (u1<=U)%nat -> (k1<=K)%nat -> (k2<=u2)%nat -> (u2<=U)%nat -> (k2<=K)%nat ->
 0<=a<=dM e -> cfL (dlam e) u1 k1<=cfL (dlam e) (S u) (length rs3) ->
 fullRoute e x4 rs3 g gf /\ 0<=hitValue P d (Z.of_N g) /\ 4*hitValue P d (Z.of_N g)<=p4 (2*S P+2) /\
 0<=d<=dM e /\
 readyGap e (rs4,G4,None,None) /\ rich P G4 /\
 ladderG e W (S u) 0 rs4 /\ length rs4=length rs3.
Proof.
 intros (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert) P x4 g gf d rs4 G4 L3 Hn HU HK Ri Mb Mc Kb Ub Vb Kc Uc Vc Ba O1.
 assert (A4:massG e W (dlam e^Z.of_nat (S u)) x4) by exact (Hin (S u) ltac:(lia)).
 assert (L4:ladderG e W (S u) 0 (newL P x4 rs3)) by exact (ladder_newG e W H4 u P x4 rs3 Hn A4 L3).
 assert (N4:length (newL P x4 rs3)=S (length rs3)) by apply newL_length.
 pose proof (ladder_okR e W U K Htest u rs3 0 L3 ltac:(lia) ltac:(lia) ltac:(lia)) as F3.
 pose proof (ladder_okR e W U K Htest _ _ 0 L4 ltac:(lia) ltac:(lia) ltac:(lia)) as F4.
 pose proof (Htest _ _ b Kb Ub Vb Mb) as (Bb & _).
 pose proof (Htest _ _ c Kc Uc Vc Mc) as (Bc & _).
 pose proof (proj1 (Forall_forall _ _) F4 _ (newL_last P x4 rs3)) as (Bd & _ & Mt). fold d in Bd,Mt.
 pose proof (paid_massG e W H4 Hl u P x4 rs3 Hn A4 L3) as Md. fold d in Md.
 pose proof (max_width _ HD) as MW. fold P in MW.
 assert (L0:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 assert (O:b<=d) by exact (mass_leG e W H4 Hl HW _ _ b d Mb Md O1).
 assert (P2:(2<=P)%nat) by (unfold P;lia).
 pose proof (hit_bounds P b c d P2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia)) as Y0.
 pose proof (Hcert _ _ _ _ b c d Mb Mc Y0) as Wn.
 assert (Sc:scanned e x4 rs3).
 { split;[exact (ok_budgetedG e HD H4 x4 rs3 F3 F4)|].
   split;[exact Mt|].
   fold P. fold d. change (lin3e257_gate.outR e x4 (length rs3)) with (exitR (dlam e) (dkap e) x4 (length rs3)). symmetry.
   apply (exit_alg (dlam e) (dkap e) x4 d (length rs3) (dlam e^Z.of_nat (S u-length rs3)*W) ltac:(lia)).
   - unfold massG in A4. rewrite A4,(cf_split (dlam e) (S u) (length rs3)) by lia. ring.
   - unfold massG in Md. rewrite Md. unfold cfL. ring. }
 pose proof (route_full e G a b c x4 rs3 HD HR Sc Ri) as SF. cbv zeta in SF. fold P in SF. fold d in SF.
 destruct (SF ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) O ltac:(lia) Wn) as (Fu & Sh0 & Sh).
 fold g gf in Fu,Sh0,Sh.
 split;[exact Fu|]. split;[exact Sh0|]. split;[exact Sh|]. split;[lia|].
 destruct Fu as (_ & G41 & En). fold P in En. fold d in En.
 destruct En as (La & T0 & T2 & B0). cbv zeta in T2,B0. fold P in T2,B0.
 split.
 { change (lin3e34_tr.B0of P (dM e)<=Z.of_N G4). unfold G4. clear - T2 B0. lia. }
 split.
 { destruct La as (_ & La2 & _). exact (rich_return P d g HR ltac:(lia) La2). }
 split;[exact (ladder_cutG _ _ _ _ _ L4)|].
 unfold rs4. rewrite cut_length,newL_length. lia.
Qed.
