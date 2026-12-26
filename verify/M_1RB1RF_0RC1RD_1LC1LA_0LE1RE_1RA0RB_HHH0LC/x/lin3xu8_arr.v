From BusyCoq Require BB62 TM.
From L3 Require lin3y03_num lin3xu0_level lin3xu0_kind lin3e221_loop lin3e671_law lin3f27_fold lin3w48_fast lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xu0_state lin3xu0_arr lin3xu0_reg lin3xu8_pass lin3xu8_entry.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3w48_fast.
Local Open Scope nat_scope.
(* lin3xu8_arr (stage lin3xu8, ROWGEN): THE ARRIVAL TEST WIDENED BY ONE CASE (the reading of lin3xu8_entry in the row states of lin3xu0_state).
   newT: row two neither Tie nor Carry, and either row three not Carry with rows four and up any state but Carry (so SPENT allowed: unpaid at 2 mod 4),
         or row three Carry (any price to the train cap 352/15 tops: no 4-tops cap) with row four Paid or Tall and rows five and up any state but Carry.
   arrT8 = lin3xu0_arr.arrT || newT, and arrival_part8 is lin3xu0_reg.arrival_part with TailLaw replaced by what both cases give: EntryOK for any root law and row two law.
   Not here (owed): row two Carry with a spent row four and up (lin3xu0_arr.entry_zeroP goes through TailLaw / quiet rows).
   Mentions no margin / rOK / commonT. *)
Local Notation rowsV := lin3xu0_state.rowsV.
Local Notation rowV := lin3xu0_state.rowV.
Local Notation Facts := lin3xu0_state.Facts.
Local Notation rstate := lin3xu0_state.rstate.
Local Notation isCarry := lin3xu0_state.isCarry.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation okPaid := lin3xu0_arr.okPaid.
Definition newT (rows:list (Z*rstate)) : bool := match rows with
 | (_,s2)::(_,s3)::us => match s2 with lin3xu0_state.Tie | lin3xu0_state.Carry => false | _ => true end &&&
   match s3 with
   | lin3xu0_state.Carry => match us with (_,s4)::us' => okPaid s4 &&& lin3xu8_pass.noCarry us' | nil => false end
   | _ => lin3xu8_pass.noCarry us end
 | _ => false end.
Definition arrT8 (X:Z) (e3:lin3w48_fast.ent) (rows:list (Z*rstate)) : bool := orb (lin3xu0_arr.arrT X e3 rows) (newT rows).
Lemma arr_keep X e3 rows : lin3xu0_arr.arrT X e3 rows=true -> arrT8 X e3 rows=true.
Proof. intro H. unfold arrT8. rewrite H. reflexivity. Qed.
Lemma new_head us : newT us=true -> lin3xu0_reg.headIs (fun s=>match s with lin3xu0_state.Tie => false | _ => true end) us=true.
Proof. destruct us as [|[U2 s2] [|[U3 s3] us]];try discriminate. intro H. apply both in H. destruct H as (H & _). destruct s2;try discriminate H;reflexivity. Qed.
Lemma new_low us : newT us=true -> lin3xu0_level.lowCarry us=true.
Proof.
 destruct us as [|[U2 s2] [|[U3 s3] us]];try discriminate. intro H. apply both in H. destruct H as (_ & H). unfold lin3xu0_level.lowCarry. cbn [List.skipn].
 destruct s3;try exact H. destruct us as [|[U4 s4] us];[discriminate H|]. apply both in H. destruct H as (O & H). cbn [List.forallb snd]. unfold lin3xu8_pass.noCarry in H. rewrite H. destruct s4;try discriminate O;reflexivity.
Qed.
Lemma nocarry_flats us : lin3xu8_pass.noCarry (lin3xu0_kind.flats us)=lin3xu8_pass.noCarry us.
Proof.
 unfold lin3xu8_pass.noCarry,lin3xu0_kind.flats. induction us as [|[U st] us IH];[reflexivity|].
 cbn [List.map List.forallb fst snd]. rewrite lin3xu0_kind.flat_carry,IH. reflexivity.
Qed.
Lemma new_flats us : newT (lin3xu0_kind.flats us)=newT us.
Proof.
 destruct us as [|[U2 s2] [|[U3 s3] us]];[reflexivity|reflexivity|].
 change (lin3xu0_kind.flats ((U2,s2)::(U3,s3)::us)) with ((U2,lin3xu0_kind.flat s2)::(U3,lin3xu0_kind.flat s3)::lin3xu0_kind.flats us).
 destruct us as [|[U4 s4] us].
 - destruct s2,s3;reflexivity.
 - change (lin3xu0_kind.flats ((U4,s4)::us)) with ((U4,lin3xu0_kind.flat s4)::lin3xu0_kind.flats us).
   cbn [newT]. pose proof (nocarry_flats us) as E1. pose proof (nocarry_flats ((U4,s4)::us)) as E2.
   change (lin3xu0_kind.flats ((U4,s4)::us)) with ((U4,lin3xu0_kind.flat s4)::lin3xu0_kind.flats us) in E2.
   destruct s2,s3;cbn [lin3xu0_kind.flat];try reflexivity;try (rewrite E2;reflexivity);destruct s4;cbn [lin3xu0_kind.flat okPaid lin3xu0_arr.okPaid];rewrite ?E1;reflexivity.
Qed.
Lemma flats_arr8 X e vs : arrT8 X e (lin3xu0_kind.flats vs)=arrT8 X e vs.
Proof. unfold arrT8. rewrite lin3xu0_kind.flats_arr,new_flats. reflexivity. Qed.
Section Arr.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation X := (lin3y03_num.scaleT k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Theorem arrival_part8 b us : Facts k 0 us -> length us=3+z -> arrT8 X (lin3w48_fast.direct k X 1) us=true ->
 exists U2 s2 tl,us=(U2,s2)::tl /\
 (s2=lin3xu0_state.Carry -> b=false -> forall R,lin3xs4_roots.RootLawB n0 R -> lin3xs4_product.EntryOK n0 z R (rowsV k 0 b us)) /\
 (s2<>lin3xu0_state.Carry -> lin3xs4_parts.SecondLaw n0 C (rowV k 0 false s2) /\ (12<=C -> C mod 4=3 -> okPaid s2=true -> lin3xs4_parts.SecondLaw n0 (S C) (rowV k 0 true s2)) /\
   (forall R Cr w2,lin3xs4_parts.RootLaw n0 Cr R -> lin3xs4_parts.SecondLaw n0 Cr w2 -> lin3xs4_product.EntryOK n0 z R (w2::rowsV k 1 false tl)) /\
   rowsV k 0 b us=rowV k 0 b s2::rowsV k 1 false tl).
Proof.
 intros F Ln A. unfold arrT8 in A. apply orb_true_iff in A. destruct A as [A|A].
 - destruct (lin3xu0_reg.arrival_part n0 z Kz Z2 Zb b us F Ln A) as (U2 & s2 & tl & E & AC & AN).
   exists U2,s2,tl. split;[exact E|]. split;[exact AC|]. intro N2. destruct (AN N2) as (S2 & S3 & T2 & Es).
   split;[exact S2|]. split;[exact S3|]. split;[|exact Es].
   intros R Cr w2 La Sl. exact (lin3xs4_parts.entry_compose n0 z Kz ltac:(lia) Zb R Cr w2 _ La Sl T2).
 - destruct us as [|[U2 s2] [|[U3 s3] us]];try discriminate A. exists U2,s2,((U3,s3)::us). split;[reflexivity|].
   cbn [newT] in A. apply both in A. destruct A as (A2 & A3).
   split;[intros ->;discriminate A2|]. intro N2.
   assert (N1:s2<>lin3xu0_state.Tie) by (intros ->;discriminate A2).
   pose proof F as F0. cbn [Facts] in F. destruct F as (F2 & _ & _ & F). cbn [length] in Ln.
   split;[exact (lin3xu0_arr.head_law n0 z Kz ltac:(lia) s2 N1 N2 F2)|].
   split;[intros L M O;exact (lin3xu0_arr.head_occ n0 z Kz ltac:(lia) s2 L M O F2)|].
   split;[|destruct s2;try reflexivity;exfalso;exact (N2 eq_refl)].
   intros R Cr w2 La Sl.
   assert (D3:s3=lin3xu0_state.Carry \/ s3<>lin3xu0_state.Carry) by (destruct s3;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]).
   destruct D3 as [->|N3].
   + destruct us as [|[U4 s4] us];[discriminate A3|]. apply both in A3. destruct A3 as (O4 & Nu). cbn [length] in Ln.
     exact (lin3xu8_entry.entry_carry8 n0 z Kz ltac:(lia) Zb R Cr w2 us U3 U4 s4 ltac:(lia) Nu O4 F La Sl).
   + assert (Nu:lin3xu8_pass.noCarry us=true) by (destruct s3;try exact A3;exfalso;exact (N3 eq_refl)).
     exact (lin3xu8_entry.entry_compose8 n0 z Kz ltac:(lia) Zb R Cr w2 us U3 s3 ltac:(lia) Nu N3 F La Sl).
Qed.
End Arr.
