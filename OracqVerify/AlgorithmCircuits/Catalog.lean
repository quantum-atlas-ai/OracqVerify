module
public import OracqVerify.AlgorithmCircuits.Arithmetic
public import OracqVerify.AlgorithmCircuits.Dynamics
public import OracqVerify.AlgorithmCircuits.Experiments
public import OracqVerify.AlgorithmCircuits.Preparation
public import OracqVerify.AlgorithmCircuits.Protocols
public import OracqVerify.AlgorithmCircuits.Queries
public import OracqVerify.AlgorithmCircuits.Spectral
public import OracqVerify.AlgorithmCircuits.Variational
public import OracqVerify.AlgorithmCircuits.Walks

public section
namespace OracqVerify.AlgorithmCircuits

def groups : List (String × List Algorithm) := [
  ("queries",queries), ("walks",walks), ("arithmetic",arithmetic), ("preparation",preparation),
  ("dynamics",dynamics), ("variational",variational), ("spectral",spectral), ("experiments",experiments),
  ("protocols",protocols)]

def algorithms : List Algorithm := groups.flatMap Prod.snd

end OracqVerify.AlgorithmCircuits
